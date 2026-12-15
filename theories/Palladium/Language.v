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
  invoke_callback : F -> Id -> W -> api_result unit Id -> W -> Prop
}.
Arguments RuntimeModel {W Id Slot F} _ _ _ _ _.
Arguments maximum {W Id Slot F} _.
Arguments lookup_length {W Id Slot F} _.
Arguments missing_length {W Id Slot F} _.
Arguments invoke_length {W Id Slot F} _.
Arguments invoke_callback {W Id Slot F} _.

Definition size_action {W Id Slot F} (m : runtime_model W Id Slot F) :=
  length_call (maximum m) (lookup_length m) (missing_length m) (invoke_length m).

(* Locals use de Bruijn indices. Copy pushes a new local containing
   the same identity. The program carries no ownership annotations. *)
Inductive code (F : Type) :=
  | Copy (source : nat) (next : code F)
  | Call (callback : F) (source : nat) (next : code F)
  | ReturnLength (source : nat)
  | ReturnConstant (value : Z).
Arguments Copy {F} _ _.
Arguments Call {F} _ _ _.
Arguments ReturnLength {F} _.
Arguments ReturnConstant {F} _.

Definition outcome (Id : Type) := api_result Z Id.
Definition machine_state (W Id : Type) := (W * option Id)%type.

Inductive process (Id F : Type) :=
  | Running (locals : list Id) (body : code F)
  | Finished (result : outcome Id).
Arguments Running {Id F} _ _.
Arguments Finished {Id F} _.

Definition finished {Id F} (p : process Id F) :=
  match p with Running _ _ => None | Finished r => Some r end.
Definition continuation {Id F} locals (next : code F) (r : api_result unit Id) :=
  match r with Returned _ => Running locals next | Raised e => Finished (Raised e) end.
Definition length_result {Id m} (r : api_result (length_value m) Id) : outcome Id :=
  match r with Returned n => Returned (length_Z n) | Raised e => Raised e end.

Section Operational.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation state := (machine_state W Id).
  Local Notation term := (process Id F).

  (* Every running instruction needs a clear indicator. An unknown
     local or an operation with no possible result is stuck. *)
  Inductive transition : term -> state -> term -> state -> Prop :=
    | CopyStep xs i x next w :
        xs !! i = Some x ->
        transition (Running xs (Copy i next)) (w,None)
          (Running (x :: xs) next) (w,None)
    | CallStep xs f i x next w r after :
        xs !! i = Some x -> invoke_callback m f x w r after ->
        transition (Running xs (Call f i next)) (w,None)
          (continuation xs next r) (after,Effects.pending r)
    | LengthStep xs i x w r after :
        xs !! i = Some x -> size_action m x w r after ->
        transition (Running xs (ReturnLength i)) (w,None)
          (Finished (length_result r)) (after,Effects.pending r)
    | ConstantStep xs z w :
        transition (Running xs (ReturnConstant z)) (w,None) (Finished (Returned z)) (w,None).

  Definition primitive p σ (observations : list unit) q τ forks :=
    observations = [] ∧ forks = ([] : list term) ∧ transition p σ q τ.

  Lemma language_laws : LanguageMixin Finished finished primitive.
  Proof.
    constructor.
    - done.
    - intros [xs body|out] v; by simpl; intros [= <-].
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
End Operational.
