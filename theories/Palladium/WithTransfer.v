From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Iris Require Import ContextManager.

(* A successful return, unlike a pending exception, is held by the
   caller across __exit__. On exit failure the return is abandoned.
   Both the return slot and the local bound by "as" can refer to the
   same object. In that case they are still two separate occurrences. *)
Definition closing_slots {Id E} (value : Id) (reason : api_result Id E)
    (out : api_result (completion Id) E) :=
  match reason,out with
  | Returned a,Raised _ => [a;value]
  | _,_ => [value]
  end.

Section Transfer.
  Context {Σ : gFunctors} {W Slot E : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Variable hold : Id -> iProp Σ.
  Local Notation refs xs := ([∗ list] x ∈ xs, hold x)%I.

  Lemma closing_balance value saved reason w out u :
    leave_context model saved reason w out u ->
    transfer hold reason ∗ hold value ⊣⊢
      completion_resources hold out ∗ refs (closing_slots value reason out).
  Proof.
    intros ([obj|err] & mid & _ & Hfinish).
    all: destruct reason as [a|e].
    - destruct Hfinish as [-> _]. by rewrite big_sepL_singleton.
    - destruct Hfinish as ([[|]|err] & ready & _ & -> & _);
        by rewrite big_sepL_singleton.
    - destruct Hfinish as [-> _].
      by rewrite big_sepL_cons big_sepL_singleton /completion_resources left_id.
    - destruct Hfinish as [-> _]. by rewrite big_sepL_singleton.
  Qed.

  Variable runtime : W -> option E -> iProp Σ.

  (* This non-reentrant profile relinquishes logical roots while
     leaving the world and pending indicator unchanged. *)
  Definition close_locals :=
    (□ ∀ xs w err, refs xs -∗ runtime w err ==∗ runtime w err)%I.

  Theorem close_suite value saved reason w out u :
    leave_context model saved reason w out u ->
    close_locals -∗ transfer hold reason -∗ hold value -∗ runtime u (pending out) ==∗
      completion_resources hold out ∗ runtime u (pending out).
  Proof.
    intros Hrun. iIntros "#Hclose Hreturn Hv Hw".
    iCombine "Hreturn Hv" as "Hboth".
    iEval (rewrite (closing_balance value _ _ _ _ _ Hrun)) in "Hboth".
    iDestruct "Hboth" as "[$ Hdrop]".
    iApply ("Hclose" with "Hdrop Hw").
  Qed.
End Transfer.
