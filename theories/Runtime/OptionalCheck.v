From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects Lookup OptionalStatus.

(* The client of an optional new-reference API consumes the returned
   object before reporting presence. Inspecting a miss or an error
   borrows the pending class and leaves the world unchanged. *)
Section Check.
  Context {W O E : Type}.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable action : effect W (option O) E.

  Definition check_action : effect W bool E :=
    λ w out after, ∃ r mid,
      action w r mid ∧ out = presence_result r ∧ after_result (λ x, release x None) r mid after.

  Theorem found w after :
    check_action w (Returned true) after <->
      ∃ x mid, action w (Returned (Some x)) mid ∧ release x None mid after.
  Proof.
    split.
    - intros ([[x|]|e] & mid & Hrun & Htag & Hafter); try done. by exists x,mid.
    - intros (x & mid & Hrun & Hafter). by exists (Returned (Some x)),mid.
  Qed.

  Theorem missing w after :
    check_action w (Returned false) after <-> action w (Returned None) after.
  Proof.
    split.
    - intros ([[x|]|e] & mid & Hrun & Htag & Hafter); try done.
      simpl in Hafter. by subst.
    - intros Hrun. by exists (Returned None),after.
  Qed.

  Theorem failed w e after :
    check_action w (Raised e) after <-> action w (Raised e) after.
  Proof.
    split.
    - intros ([[x|]|err] & mid & Hrun & Htag & Hafter); try done.
      simpl in Hafter. injection Htag as ->. by subst.
    - intros Hrun. by exists (Raised e),after.
  Qed.

  Theorem as_presence (m : lookup_model W O E) w out after :
    (∀ x before last, release x None before last <-> discard_value m x before last) ->
    check_action w out after <-> check_optional m (action w) Propagate out after.
  Proof.
    intros Hdrop. rewrite checked_presence.
    split; intros (r & mid & Hrun & -> & Hstep); exists r,mid.
    all: split; first done.
    all: split; first done.
    all: destruct r as [[x|]|err]; try done.
    - by apply Hdrop.
    - by apply Hdrop.
  Qed.
End Check.
