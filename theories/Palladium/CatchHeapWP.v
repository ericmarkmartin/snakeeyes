From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing ExceptionStack.
From SnakeEyes.Iris Require Import Ownership Reference Collection Tracing MethodGraph.
From SnakeEyes.Palladium Require Import StatementRaise StatementRaiseWP CatchHeap.

Local Open Scope nat_scope.
Definition error_record kind (w : link_world) :=
  match kind with
  | InvalidType => linked_record 33 w.1
  | FailedGuard => linked_record 39 w.2
  end.

Lemma report_record kind w :
  object_at (catch_heap w) (replacement_id kind) (error_record kind w).
Proof. by destruct kind. Qed.
Lemma update_context kind w :
  <[replacement_id kind := Some (put_attribute (error_record kind w) context_key 13)]>
    (catch_heap w) = catch_heap (mark_context kind w).
Proof.
  have Hput c b : put_attribute (linked_record c b) context_key 13 = linked_record c true.
  { destruct b; last done. by rewrite /linked_record /put_attribute /= insert_insert_eq. }
  destruct kind; cbn [error_record replacement_id mark_context]; rewrite Hput /catch_heap.
  - by rewrite insert_insert_eq.
  - by rewrite (insert_insert_ne _ 17 16) // insert_insert_eq.
Qed.

Section Ownership.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation state w := (graph_state γ id (catch_heap w)).
  Definition catch_extra w := group_facts γ (records (catch_heap w)).

  Lemma mark_owned kind w :
    state w None -∗ catch_extra w ==∗
    state (mark_context kind w) None ∗ catch_extra (mark_context kind w).
  Proof.
    iIntros "Hg Hfacts". iDestruct "Hg" as (rs) "[Hs _]".
    have Hlive : live (catch_heap w) 13 by exists (linked_record 31 false).
    iMod (traced_put_attribute γ _ rs _ _ context_key 13 (report_record kind w) Hlive
      with "[$Hs $Hfacts]") as "H".
    rewrite update_context. iDestruct "H" as "[Hs $]". iModIntro. iExists rs. by iFrame.
  Qed.

  (* Installing the context keeps every existing root, including
     the handled root for 13. A different root for the new pending
     exception is acquired before the edit. *)
  Theorem report_control kind active :
    ⊢ inactive_control γ catch_heap catch_extra (report kind active).
  Proof.
    iIntros "!>" (w e u [-> ->]) "Hg Hfacts".
    have Hlive : live (catch_heap w) (replacement_id kind) by eexists; apply report_record.
    iMod (graph_acquire _ _ _ _ _ Hlive with "Hg") as "[Hg He]".
    rewrite (indicator_transfer _ _ _ (Some (replacement_id kind))). iFrame "He".
    destruct (Nat.eqb active 13); last by iFrame.
    iApply (mark_owned with "Hg Hfacts").
  Qed.

  Theorem fallback_control s :
    ⊢ inactive_control γ catch_heap catch_extra (call_failure s).
  Proof.
    unfold call_failure. destruct (visible_handler s).
    - apply report_control.
    - apply reserved_control. intros w. by exists (linked_record 31 false).
  Qed.
End Ownership.
