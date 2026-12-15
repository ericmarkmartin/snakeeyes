From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Palladium Require Import Language Scope Named Lowering.

(* An object-valued frame has a separate result channel. The object
   identity never passes through the scalar stack. Ordinary operations
   require the channel to be empty and leave it empty. *)
Definition result_world W Id := (W * option Id)%type.

Inductive result_call (F : Type) :=
  | Invoke (f : F)
  | PublishResult.
Arguments Invoke {F} _.
Arguments PublishResult {F}.

Definition ReturnObject {F} i : code (result_call F) :=
  Call PublishResult i (ReturnConstant 0%Z).
Definition NReturnObject {Name F} (name : Name) : named Name (result_call F) :=
  NCall PublishResult name (NReturnConstant 0%Z).

Lemma lower_return_object `{EqDecision Name} {F} xs zs (name : Name) i :
  resolve name xs = Some i ->
  lower xs zs (NReturnObject (F := F) name) = Some (ReturnObject i).
Proof. intros Hi. simpl. by rewrite Hi. Qed.

Definition result_channel {Id} (r : api_result Id Id) :=
  match r with Returned x => Some x | Raised _ => None end.
Definition result_status {Id} (r : api_result Id Id) : outcome Id :=
  match r with Returned _ => Returned 0%Z | Raised e => Raised e end.

Definition decode_object {Id} (channel : option Id) (status : outcome Id) : option (api_result Id Id) :=
  match channel, status with
  | Some x, Returned 0%Z => Some (Returned x)
  | None, Raised e => Some (Raised e)
  | _, _ => None
  end.

Lemma decode_object_exact {Id} channel status (r : api_result Id Id) :
  decode_object channel status = Some r <->
    channel = result_channel r ∧ status = result_status r.
Proof.
  split.
  - destruct channel as [x|], status as [[|p|p]|e]; simpl; try discriminate;
      by intros [= <-].
  - intros [-> ->]. by destruct r.
Qed.

Section Language.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation world := (result_world W Id).
  Implicit Types (s t : world) (x : Id).

  Definition before_return {A} (action : Id -> W -> A -> W -> Prop) x s out t :=
    s.2 = None ∧ action x s.1 out t.1 ∧ t.2 = None.

  Definition publish x s (out : api_result unit Id) t :=
    s.2 = None ∧ out = Returned tt ∧ t = (s.1,Some x).

  Definition return_model : runtime_model world Id Slot (result_call F) :=
    RuntimeModel (maximum m)
      (λ s, lookup_length m s.1)
      (before_return (missing_length m))
      (λ k, before_return (invoke_length m k))
      (λ f, match f with
            | Invoke k => before_return (invoke_callback m k)
            | PublishResult => publish
            end)
      (λ n, before_return (read_payload m n))
      (λ s, exception_instance m s.1).

  (* The two transitions are visible in the original small-step
     machine. First publish the selected local, then exit normally. *)
  Theorem return_object_steps xs zs i x w :
    xs !! i = Some x ->
    nsteps (Λ := palladium return_model) 2
      ([InFrame xs zs (ReturnObject i)],((w,None),None)) []
      ([Finished (Returned 0%Z)],((w,Some x),None)).
  Proof.
    intros Hi.
    eapply (nsteps_l (Λ := palladium return_model) _
      _ ([InFrame xs zs (ReturnConstant 0%Z)],((w,Some x),None)) _ [] []).
    - eapply (step_atomic (Λ := palladium return_model) _ _ _ _ [] [] []); try done.
      split; first done. split; first done.
      eapply CallStep with (x := x) (r := Returned tt) (after := (w,Some x)); done.
    - eapply (nsteps_l (Λ := palladium return_model) _
        _ ([Finished (Returned 0%Z)],((w,Some x),None)) _ [] []); last constructor.
      eapply (step_atomic (Λ := palladium return_model) _ _ _ _ [] [] []); try done.
      split; first done. split; first done.
      apply ConstantStep.
  Qed.
End Language.
