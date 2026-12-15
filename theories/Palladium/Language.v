From Stdlib Require Import ZArith.
From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Length.
Require SnakeEyes.Runtime.Effects.

(* A callback label is resolved by the runtime. The relation describes
   a completed invocation, including any nested effects. Both relations
   may be nondeterministic and partial. *)
Record runtime_model (W Id Slot F : Type) := RuntimeModel {
  maximum : Z;
  lookup_length : W -> Id -> option Slot;
  missing_length : Id -> W -> Id -> W -> Prop;
  invoke_length : Slot -> Id -> W -> api_result (length_value maximum) Id -> W -> Prop;
  invoke_callback : F -> Id -> W -> api_result unit Id -> W -> Prop;
  (* A direct payload read. Dynamic __getitem__ dispatch is a different action. *)
  read_payload : Z -> Id -> W -> api_result Id Id -> W -> Prop;
  exception_instance : W -> Id -> Prop
}.
Arguments RuntimeModel {W Id Slot F} _ _ _ _ _ _ _.
Arguments maximum {W Id Slot F} _.
Arguments lookup_length {W Id Slot F} _.
Arguments missing_length {W Id Slot F} _.
Arguments invoke_length {W Id Slot F} _.
Arguments invoke_callback {W Id Slot F} _.
Arguments read_payload {W Id Slot F} _.
Arguments exception_instance {W Id Slot F} _.

Definition runtime_action (W Id A : Type) := Id -> W -> api_result A Id -> W -> Prop.

(* Change the callback table and length bodies while retaining the
   original lookup, payload access and exception protocol. *)
Definition runtime_layer {W Id Slot F G} (m : runtime_model W Id Slot F)
    (impl : G -> runtime_action W Id unit)
    (methods : Slot -> runtime_action W Id (length_value (maximum m))) :=
  RuntimeModel (maximum m) (lookup_length m) (missing_length m) methods
    impl (read_payload m) (exception_instance m).

Definition size_action {W Id Slot F} (m : runtime_model W Id Slot F) :=
  length_call (maximum m) (lookup_length m) (missing_length m) (invoke_length m).

(* Locals use de Bruijn indices. Copy pushes a new local containing
   the same identity. The program carries no ownership annotations. *)
Inductive code (F : Type) :=
  | Copy (source : nat) (next : code F)
  | Call (callback : F) (source : nat) (next : code F)
  | ReturnLength (source : nat)
  | ReturnConstant (value : Z)
  | BindLength (source : nat) (next : code F)
  | IfZero (register : nat) (zero nonzero : code F)
  | ReturnScalar (register : nat)
  | BindItem (source : nat) (index : Z) (next : code F)
  | TryCall (callback : F) (source : nat) (success failure : code F)
  | RaiseLocal (source : nat).
Arguments Copy {F} _ _.
Arguments Call {F} _ _ _.
Arguments ReturnLength {F} _.
Arguments ReturnConstant {F} _.
Arguments BindLength {F} _ _.
Arguments IfZero {F} _ _ _.
Arguments ReturnScalar {F} _.
Arguments BindItem {F} _ _ _.
Arguments TryCall {F} _ _ _ _.
Arguments RaiseLocal {F} _.

Definition outcome (Id : Type) := api_result Z Id.
Definition machine_state (W Id : Type) := (W * option Id)%type.

Inductive process (Id F : Type) :=
  | InFrame (locals : list Id) (scalars : list Z) (body : code F)
  | Finished (result : outcome Id)
  | Catching (locals : list Id) (scalars : list Z) (error : Id) (failure : code F).
Arguments InFrame {Id F} _ _ _.
Arguments Finished {Id F} _.
Arguments Catching {Id F} _ _ _ _.

(* Registers hold raw scalar results. Copy extends only the object
   locals. A successful BindLength extends only the register stack. *)
Definition Running {Id F} (xs : list Id) (body : code F) := InFrame xs [] body.

Definition finished {Id F} (p : process Id F) :=
  match p with Finished r => Some r | _ => None end.
Definition resume {Id F} locals scalars (next : code F) (r : api_result unit Id) :=
  match r with Returned _ => InFrame locals scalars next | Raised e => Finished (Raised e) end.
Definition try_resume {Id F} locals scalars (success failure : code F) (r : api_result unit Id) :=
  match r with
  | Returned _ => InFrame locals scalars success
  | Raised e => Catching locals scalars e failure
  end.
Definition continuation {Id F} locals (next : code F) (r : api_result unit Id) :=
  resume locals [] next r.
Definition bind_result {Id F m} locals scalars (next : code F)
    (r : api_result (length_value m) Id) :=
  match r with
  | Returned n => InFrame locals (length_Z n :: scalars) next
  | Raised e => Finished (Raised e)
  end.
Definition bind_object {Id F} locals scalars (next : code F) (r : api_result Id Id) :=
  match r with
  | Returned y => InFrame (y :: locals) scalars next
  | Raised e => Finished (Raised e)
  end.
Definition branch {F} (z : Z) (yes no : code F) := if decide (z = 0%Z) then yes else no.
Definition length_result {Id m} (r : api_result (length_value m) Id) : outcome Id :=
  match r with Returned n => Returned (length_Z n) | Raised e => Raised e end.

Section Operational.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation state := (machine_state W Id).
  Local Notation term := (process Id F).

  (* Each InFrame instruction needs a clear indicator. Catching
     transfers the pending exception to a fresh local. An unknown
     local or an operation with no possible result is stuck. *)
  Inductive transition : term -> state -> term -> state -> Prop :=
    | CopyStep {zs} xs i x next w :
        xs !! i = Some x ->
        transition (InFrame xs zs (Copy i next)) (w,None)
          (InFrame (x :: xs) zs next) (w,None)
    | CallStep {zs} xs f i x next w r after :
        xs !! i = Some x -> invoke_callback m f x w r after ->
        transition (InFrame xs zs (Call f i next)) (w,None)
          (resume xs zs next r) (after,Effects.pending r)
    | LengthStep {zs} xs i x w r after :
        xs !! i = Some x -> size_action m x w r after ->
        transition (InFrame xs zs (ReturnLength i)) (w,None)
          (Finished (length_result r)) (after,Effects.pending r)
    | ConstantStep {zs} xs z w :
        transition (InFrame xs zs (ReturnConstant z)) (w,None) (Finished (Returned z)) (w,None)
    | BindLengthStep {zs} xs i x next w r after :
        xs !! i = Some x -> size_action m x w r after ->
        transition (InFrame xs zs (BindLength i next)) (w,None)
          (bind_result xs zs next r) (after,Effects.pending r)
    | IfZeroStep {zs} xs i z yes no w :
        zs !! i = Some z ->
        transition (InFrame xs zs (IfZero i yes no)) (w,None)
          (InFrame xs zs (branch z yes no)) (w,None)
    | ScalarStep {zs} xs i z w :
        zs !! i = Some z ->
        transition (InFrame xs zs (ReturnScalar i)) (w,None) (Finished (Returned z)) (w,None)
    | BindItemStep {zs} xs i n x next w r after :
        xs !! i = Some x -> read_payload m n x w r after ->
        transition (InFrame xs zs (BindItem i n next)) (w,None)
          (bind_object xs zs next r) (after,Effects.pending r)
    | TryCallStep {zs} xs f i x success failure w r after :
        xs !! i = Some x -> invoke_callback m f x w r after ->
        transition (InFrame xs zs (TryCall f i success failure)) (w,None)
          (try_resume xs zs success failure r) (after,Effects.pending r)
    | CaptureStep {zs} xs e failure w :
        transition (Catching xs zs e failure) (w,Some e)
          (InFrame (e::xs) zs failure) (w,None)
    | RaiseStep {zs} xs i e w :
        xs !! i = Some e -> exception_instance m w e ->
        transition (InFrame xs zs (RaiseLocal i)) (w,None)
          (Finished (Raised e)) (w,Some e).

  Definition primitive p σ (observations : list unit) q τ forks :=
    observations = [] ∧ forks = ([] : list term) ∧ transition p σ q τ.

  Lemma language_laws : LanguageMixin Finished finished primitive.
  Proof.
    constructor.
    - done.
    - intros [xs zs body|out|xs zs e failure] v; by simpl; intros [= <-].
    - intros p σ obs q τ forks (_ & _ & Hstep). by destruct Hstep.
  Qed.

  Definition palladium : language := Language language_laws.

  Lemma reducible_iff p σ :
    reducible (Λ := palladium) p σ <-> ∃ q τ, transition p σ q τ.
  Proof.
    split.
    - intros (obs & q & τ & forks & _ & _ & Hstep). by exists q, τ.
    - intros (q & τ & Hstep). by exists [], q, τ, [].
  Qed.

  Lemma unbound_stuck xs w i next :
    xs !! i = None ->
    stuck (Λ := palladium) (Running xs (Copy i next)) (w,None).
  Proof.
    intros Hunbound. split; first done.
    intros obs q τ forks (_ & _ & Hstep). inversion Hstep; subst; congruence.
  Qed.
  Lemma unbound_scalar_stuck xs zs w i :
    zs !! i = None ->
    stuck (Λ := palladium) (InFrame xs zs (ReturnScalar i)) (w,None).
  Proof.
    intros Hunbound. split; first done.
    intros obs q τ forks (_ & _ & Hstep). inversion Hstep; subst; congruence.
  Qed.

  Lemma invalid_raise_stuck xs zs w i x :
    xs !! i = Some x -> ¬ exception_instance m w x ->
    stuck (Λ := palladium) (InFrame xs zs (RaiseLocal i)) (w,None).
  Proof.
    intros Hi Hbad. split; first done.
    intros obs q τ forks (_ & _ & Hstep).
    inversion Hstep; subst; congruence.
  Qed.
End Operational.
