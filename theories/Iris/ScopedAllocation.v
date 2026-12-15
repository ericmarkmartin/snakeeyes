From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership Allocation Tracing MethodGraph TracingUpdates.

Section Scope.
  Context `{Countable Id, !objectsG Σ Id}.
  Implicit Types (γ : object_names) (h : object_heap Id) (rs : gmultiset Id)
    (x y : Id) (d v : object_record Id).

  (* Tombstones for fresh identities preserve every previous object and
     edge. Retiring a temporary never makes its identity fresh again. *)
  Lemma closed_with_tombstone h x :
    heap_closed h -> h !! x = None -> heap_closed (<[x := None]> h).
  Proof.
    intros Hclosed Hfresh.
    have Hsame : ∀ y d, object_at (<[x := None]> h) y d <-> object_at h y d.
    { intros y d. rewrite /object_at. destruct (decide (x = y)) as [->|Hne].
      - by rewrite lookup_insert_eq Hfresh.
      - by rewrite lookup_insert_ne. }
    intros y d Hy. apply Hsame in Hy. eapply record_valid_mono; last exact (Hclosed _ _ Hy).
    - intros z [r Hr]. exists r. by apply Hsame.
    - intros z (r & bases & Hr & Hkind). exists r, bases. by rewrite Hsame.
  Qed.

  Lemma allocate_scoped γ h rs x d :
    h !! x = None -> record_valid (<[x := Some d]> h) d ->
    tracing_state γ h rs ==∗ tracing_state γ (<[x := Some d]> h) (rs ⊎ {[+ x +]}) ∗ root γ x.
  Proof.
    iIntros (Hfresh Hv) "Hs".
    iMod (traced_allocate _ _ _ _ _ Hfresh Hv with "Hs") as "Hs".
    iApply (traced_root with "Hs"). exists d. by rewrite /object_at lookup_insert_eq.
  Qed.

  Lemma discard_scoped γ h rs x d :
    heap_closed h -> h !! x = None -> x ∉ rs ->
    tracing_state γ (<[x := Some d]> h) (rs ⊎ {[+ x +]}) -∗ root γ x ==∗
      tracing_state γ (<[x := None]> h) rs ∗ retired γ x.
  Proof.
    iIntros (Hclosed Hfresh Hfree) "Hs Hx".
    iMod (traced_drop with "Hs Hx") as "Hs".
    have Hobj : object_at (<[x := Some d]> h) x d by rewrite /object_at lookup_insert_eq.
    iMod (traced_retire _ _ _ x d Hobj Hfree
      (fresh_no_incoming _ _ _ Hclosed Hfresh) with "Hs") as "[Hs $]".
    by rewrite insert_insert_eq.
  Qed.

  (* The inner temporary may retain the outer one. Dropping in the
     opposite order would require additional evidence about its edges. *)
  Lemma discard_nested γ h rs x d y v :
    heap_closed h -> h !! x = None -> h !! y = None -> x ≠ y ->
    record_valid (<[x := Some d]> h) d -> x ∉ rs -> y ∉ rs ->
    tracing_state γ (<[y := Some v]> (<[x := Some d]> h))
      (rs ⊎ {[+ x +]} ⊎ {[+ y +]}) -∗ root γ y -∗ root γ x ==∗
      tracing_state γ (<[x := None]> (<[y := None]> h)) rs ∗ retired γ y ∗ retired γ x.
  Proof.
    iIntros (Hclosed Hx Hy Hne Hd Hfree Hother) "Hs Hy Hx".
    iMod (discard_scoped γ _ _ y v (heap_allocate _ _ _ Hclosed Hx Hd)
      with "Hs Hy") as "[Hs $]".
    { by rewrite lookup_insert_ne. }
    { rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton. naive_solver. }
    iEval (rewrite insert_insert_ne; last congruence) in "Hs".
    have Hfresh : (<[y := None]> h) !! x = None.
    { rewrite lookup_insert_ne; [exact Hx|congruence]. }
    iApply (discard_scoped γ _ _ _ _ (closed_with_tombstone _ _ Hclosed Hy)
      Hfresh Hfree with "Hs Hx").
  Qed.
End Scope.
