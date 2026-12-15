From Stdlib Require Import Bool ZArith.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.Palladium Require Import Language Scope Named Lowering Sequences Analysis Infer
  ReturnObject.

(* Each abstract local says whether it is known to be the tracked
   receiver. False gives no information about inequality. An optional
   list of the same facts describes the current payload. *)
Definition marks {Id} (x : Id) (xs : list Id) flags :=
  Forall2 (λ y b, b = true -> y = x) xs flags.

Definition item_marks {Id} (x : Id) items (rows : option (list bool)) :=
  match rows with Some flags => marks x items flags | None => True end.

Definition alias_bits {Id} `{EqDecision Id} (x : Id) (items : list Id) :=
  (λ y, bool_decide (y = x)) <$> items.

Definition rows_after mode f (rows : option (list bool)) :=
  match mode with
  | ForgetWrites => if writes_payload f then None else rows
  | TrackUpdates =>
      match f with
      | ClearList => Some []
      | AppendSelf | TryAppendSelf => (λ bs, bs ++ [true]) <$> rows
      | _ => rows
      end
  end.

Inductive delivery :=
  | NeverReturns
  | LiveResult
  | SequenceResult (family : array_kind) (info : facts).
Record object_report := ObjectReport { delivers_shape : delivery; may_error : bool }.
Definition returns_error := ObjectReport NeverReturns true.
Definition add_failure b r := ObjectReport (delivers_shape r) (b || may_error r).
Definition returns_local (b : bool) family info :=
  ObjectReport (if b then SequenceResult family info else LiveResult) false.

(* A read from an unknown row might raise. If it succeeds, the
   result gets an independent root without any alias guarantee. *)
Definition read_summary (rows : option (list bool)) n (K : bool -> option object_report) :=
  match rows with
  | None => add_failure true <$> K false
  | Some flags =>
      match at_index flags n with Some b => K b | None => Some returns_error end
  end.

Definition passive f := match f with Keep | InspectRecord => true | _ => false end.

Section Check.
  Variable mode : precision.
  Variable limit : Z.
  Variable family : array_kind.

  Fixpoint infer_objects info rows (flags : list bool) (body : code (result_call hook)) : option object_report :=
    match body with
    | Copy i next =>
        match flags !! i with
        | Some b => infer_objects info rows (b::flags) next
        | None => None
        end
    | Call PublishResult i (ReturnConstant 0%Z) =>
        (λ b, returns_local b family info) <$> flags !! i
    | Call (Invoke f) i next =>
        if always_aborts f then Some returns_error
        else if passive f then infer_objects info rows flags next
        else if allowed family f then
          match flags !! i with
          | Some true => add_failure (may_raise f) <$>
              infer_objects (update_facts mode f info) (rows_after mode f rows) flags next
          | _ => None
          end
        else None
    | BindItem i n next =>
        match flags !! i with
        | Some true => read_summary rows n (λ b, infer_objects info rows (b::flags) next)
        | _ => None
        end
    | _ => None
    end.

  Definition analyze_objects info rows body :=
    if check_scope 1 0 body then infer_objects info rows [true] body else None.

  (* With just a root a length call can produce a bounded result or
     raise. Inspecting a live object does not require a payload fact. *)
  Fixpoint infer_live (body : code hook) : option report :=
    match body with
    | Copy _ next => infer_live next
    | Call f _ next => if passive f then infer_live next else None
    | ReturnConstant z => Some (single_value z)
    | ReturnLength _ => Some (Report (Some (Interval 0 limit)) true)
    | _ => None
    end.

  Definition analyze_caller r next :=
    if check_scope 1 0 next then
      match delivers_shape r with
      | NeverReturns => Some only_error
      | LiveResult => add_error (may_error r) <$> infer_live next
      | SequenceResult k info => add_error (may_error r) <$> analyze mode limit k info next
      end
    else None.

  Definition analyze_frames info rows body next :=
    match analyze_objects info rows body with
    | Some r => analyze_caller r next
    | None => None
    end.

  Definition analyze_named_frames {Name} `{EqDecision Name} (name arg : Name) info rows body next :=
    match lower [name] [] body, lower [arg] [] next with
    | Some c, Some k => analyze_frames info rows c k
    | _, _ => None
    end.

  Definition check_frames {Name} `{EqDecision Name} (name arg : Name) info rows body next value :=
    match analyze_named_frames name arg info rows body next with
    | Some r => proves_value r value
    | None => false
    end.
End Check.
