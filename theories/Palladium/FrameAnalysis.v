From Stdlib Require Import Bool ZArith.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.Palladium Require Import Language Scope Named Lowering Sequences Analysis Infer
  ReturnObject DispatchJoin.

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

Definition independent_hook f :=
  match f with Keep | InspectRecord | MayFail | AbortCall => true | _ => false end.

Definition passive f := match f with Keep | InspectRecord => true | _ => false end.

(* A length operation can affect the sequence row and the result
   shape. A reader supplies both the stored aliases after success
   and the scalar or exception report computed for this call. *)
Definition object_reader :=
  facts -> option (list bool) -> option (facts * option (list bool) * report).

Definition primitive_object_read limit : object_reader :=
  λ info rows, Some (info,rows,measure limit info).

Definition object_step :=
  facts -> option (list bool) ->
    (facts -> option (list bool) -> report -> option object_report) -> option object_report.

Definition one_object_read (read : object_reader) : object_step :=
  λ info rows visit,
    match read info rows with
    | Some (changed,updated,r) => visit changed updated r
    | None => None
    end.

Definition no_reader : object_reader := λ _ _, None.

Definition after_measurement measured (visit : interval -> option object_report) :=
  match success measured with
  | None => Some returns_error
  | Some r => add_failure (exceptional measured) <$> visit r
  end.

Local Instance slot_dec : EqDecision length_slot.
Proof. solve_decision. Defined.
Local Instance kind_dec : EqDecision array_kind.
Proof. solve_decision. Defined.

Definition common_fact {A} `{EqDecision A} (a b : option A) :=
  if decide (a = b) then a else None.

Definition common_facts a b :=
  Facts (common_fact (stored_count a) (stored_count b))
    (common_fact (known_slot a) (known_slot b)).

(* Only normal branches constrain the delivered value. Preserve
   receiver identity, count and effective slot independently. *)
Definition merge_shape a b :=
  match a, b with
  | NeverReturns, _ => b
  | _, NeverReturns => a
  | SequenceResult k p, SequenceResult l q =>
      if decide (k = l) then SequenceResult k (common_facts p q) else LiveResult
  | _, _ => LiveResult
  end.

Definition merge_objects a b :=
  ObjectReport (merge_shape (delivers_shape a) (delivers_shape b)) (may_error a || may_error b).

Definition choose_object test (yes no : option object_report) :=
  match classify test with
  | ZeroOnly => yes
  | NonzeroOnly => no
  | EitherCase => merge_branches merge_objects yes no
  end.

Definition object_hook_paths f :=
  combine_paths merge_objects (negb (always_aborts f)) (may_raise f).

Definition can_invoke family f alias :=
  independent_hook f || (alias && allowed family f).

Section Check.
  Variable mode : precision.
  Variable limit : Z.
  Variable family : array_kind.

  Fixpoint infer_object_effects (read : object_step) info rows
      (flags errs : list bool) (rs : list interval) (body : code (result_call hook)) : option object_report :=
    match body with
    | Copy i next =>
        match flags !! i with
        | Some b => infer_object_effects read info rows (b::flags) (default false (errs !! i)::errs) rs next
        | None => None
        end
    | Call PublishResult i (ReturnConstant 0%Z) =>
        (λ b, returns_local b family info) <$> flags !! i
    | Call (Invoke f) i next =>
        if always_aborts f then Some returns_error
        else match flags !! i with
             | Some alias =>
                 if can_invoke family f alias then
                   add_failure (may_raise f) <$> infer_object_effects read (update_facts mode f info)
                     (rows_after mode f rows) flags errs rs next
                 else None
             | None => None
             end
    | BindLength i next =>
        match flags !! i with
        | Some true => read info rows (λ changed updated r,
            after_measurement r (λ range,
              infer_object_effects read changed updated flags errs (range::rs) next))
        | _ => None
        end
    | IfZero i yes no =>
        match rs !! i with
        | Some range => choose_object range
            (infer_object_effects read info rows flags errs rs yes)
            (infer_object_effects read info rows flags errs rs no)
        | None => None
        end
    | BindItem i n next =>
        match flags !! i with
        | Some true => read_summary rows n (λ b, infer_object_effects read info rows (b::flags) (false::errs) rs next)
        | _ => None
        end
    | TryCall (Invoke f) i yes no =>
        match flags !! i with
        | Some alias =>
            if can_invoke family f alias then
              object_hook_paths f
                (infer_object_effects read (update_facts mode f info)
                  (rows_after mode f rows) flags errs rs yes)
                (infer_object_effects read info rows (false::flags) (true::errs) rs no)
            else None
        | None => None
        end
    | RaiseLocal i => if default false (errs !! i) then Some returns_error else None
    | _ => None
    end.

  Definition infer_object_paths read info rows flags :=
    infer_object_effects read info rows flags (replicate (length flags) false).

  Definition infer_object_with read := infer_object_paths (one_object_read read).

  Definition infer_objects info rows flags :=
    infer_object_with no_reader info rows flags [].

  Definition analyze_object_paths read info rows body :=
    if check_scope 1 0 body then infer_object_paths read info rows [true] [] body else None.

  Definition analyze_object_with read := analyze_object_paths (one_object_read read).
  Definition analyze_objects := analyze_object_with no_reader.

  (* A root-only caller may measure its result when the runtime
     has a length contract which needs no payload precondition. *)
  Fixpoint infer_live_with (unknown_read : option report) (body : code hook) : option report :=
    match body with
    | Copy _ next => infer_live_with unknown_read next
    | Call f _ next => if passive f then infer_live_with unknown_read next else None
    | ReturnConstant z => Some (single_value z)
    | ReturnLength _ => unknown_read
    | _ => None
    end.

  Definition analyze_caller_with (unknown_read : option report)
      (paths : array_kind -> read_step) r next :=
    if check_scope 1 0 next then
      match delivers_shape r with
      | NeverReturns => Some only_error
      | LiveResult => add_error (may_error r) <$> infer_live_with unknown_read next
      | SequenceResult k info => add_error (may_error r) <$> analyze_paths mode k (paths k) info next
      end
    else None.

  Definition analyze_frame_paths read unknown_read paths info rows body next :=
    match analyze_object_paths read info rows body with
    | Some r => analyze_caller_with unknown_read paths r next
    | None => None
    end.

  Definition analyze_frames_with read := analyze_frame_paths (one_object_read read).

  Definition analyze_linked_paths {Name} `{EqDecision Name}
      read unknown_read paths (name arg : Name) info rows body next :=
    match lower [name] [] body, lower [arg] [] next with
    | Some c, Some k => analyze_frame_paths read unknown_read paths info rows c k
    | _, _ => None
    end.

  Definition analyze_linked {Name} `{EqDecision Name} read :=
    analyze_linked_paths (Name := Name) (one_object_read read).

  Definition unknown_length := Some (Report (Some (Interval 0 limit)) true).
  Definition primitive_paths := λ _ : array_kind, one_read (primitive_read limit).

  Definition infer_live := infer_live_with unknown_length.
  Definition analyze_caller := analyze_caller_with unknown_length primitive_paths.
  Definition analyze_frames := analyze_frames_with (primitive_object_read limit)
    unknown_length primitive_paths.
  Definition analyze_named_frames {Name} `{EqDecision Name} :=
    analyze_linked (Name := Name) (primitive_object_read limit) unknown_length primitive_paths.

  Definition check_frames {Name} `{EqDecision Name} (name arg : Name) info rows body next value :=
    match analyze_named_frames name arg info rows body next with
    | Some r => proves_value r value
    | None => false
    end.
End Check.
