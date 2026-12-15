From iris.base_logic.lib Require Import ghost_map.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ObjectTable.
From SnakeEyes.Iris Require Import Ownership RootList ArgumentList.

Definition tableΣ (Id Data : Type) `{Countable Id} : gFunctors :=
  #[objectsΣ Id; ghost_mapΣ Id Data].

Section Table.
  Context {Data : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id Data}.
  Variable describe : Data -> object_record Id.
  Implicit Types (w : table_world Id Data) (γ : object_names) (η : gname)
    (roots : gmultiset Id) (x y : Id) (d : Data).

  Definition table_store γ η w roots :=
    (⌜agrees describe w⌝ ∗ object_store γ (table_heap w) roots ∗
      ghost_map_auth η 1 (rows w))%I.

  Definition table_fact γ η x q d :=
    (object_fact γ x q (describe d) ∗ x ↪[η]{#q} d)%I.

  Global Instance table_fact_fractional γ η x d :
    Fractional (λ q, table_fact γ η x q d).
  Proof. unfold table_fact. apply _. Qed.
  Global Instance table_fact_as_fractional γ η x q d :
    AsFractional (table_fact γ η x q d) (λ r, table_fact γ η x r d) q.
  Proof. split; [done|apply _]. Qed.

  Lemma empty_table γ h roots :
    object_store γ h roots ==∗ ∃ η, table_store γ η (TableWorld h ∅) roots.
  Proof.
    iIntros "Hs". iMod (ghost_map_alloc_empty (K:=Id) (V:=Data)) as (η) "Hm".
    iModIntro. iExists η. rewrite /table_store /=. iFrame.
    iPureIntro. intros x d. by rewrite /= lookup_empty.
  Qed.

  Lemma table_lookup γ η w roots x q d :
    table_store γ η w roots -∗ table_fact γ η x q d -∗
    ⌜rows w !! x = Some d ∧ object_at (table_heap w) x (describe d)⌝.
  Proof.
    iIntros "(%Hag & _ & Hrows) [_ Hx]".
    iDestruct (ghost_map_lookup with "Hrows Hx") as %Hx.
    iPureIntro. by split; [done|apply Hag].
  Qed.

  Lemma table_agree γ η x q r d d' :
    table_fact γ η x q d -∗ table_fact γ η x r d' -∗ ⌜d = d'⌝.
  Proof. iIntros "[_ Hx] [_ Hy]". by iApply (ghost_map_elem_agree with "Hx Hy"). Qed.

  Lemma allocate_row γ η w roots x d :
    table_heap w !! x = None -> record_valid (table_heap w) (describe d) ->
    table_store γ η w roots ==∗
    table_store γ η (install_row describe w x d) (roots ⊎ {[+ x +]}) ∗
    table_fact γ η x 1 d ∗ root γ x.
  Proof.
    iIntros (Hfresh Hvalid) "(%Hag & Hs & Hrows)".
    iMod (ghost_map_insert x d (fresh_row _ _ _ Hag Hfresh) with "Hrows") as "[Hrows Hx]".
    iMod (object_allocate _ _ _ x _ Hfresh (new_row_valid _ _ _ _ Hfresh Hvalid)
      with "Hs") as "[Hs Hd]".
    iMod (root_acquire _ _ _ x with "Hs") as "[Hs Hr]".
    { exists (describe d). by rewrite /object_at lookup_insert_eq. }
    iModIntro. rewrite /table_store /table_fact /=. iFrame.
    iPureIntro. by apply install_agrees.
  Qed.

  (* The inputs need only cover the stored edges. One borrowed root
     suffices even when two fields point to the same object. *)
  Lemma allocate_linked γ η w roots x d cls refs loans :
    describe d = ObjectRecord cls Ordinary ∅ refs -> covers loans refs ->
    table_heap w !! x = None -> is_class (table_heap w) cls ->
    table_store γ η w roots -∗ list_roots γ loans ==∗
    ⌜record_valid (table_heap w) (describe d)⌝ ∗
    table_store γ η (install_row describe w x d) (roots ⊎ {[+ x +]}) ∗
    table_fact γ η x 1 d ∗ root γ x ∗ list_roots γ loans.
  Proof.
    iIntros (Hrow Hcover Hfresh Hclass) "Hs Hl".
    iAssert ⌜record_valid (table_heap w) (describe d)⌝%I as %Hvalid.
    { iDestruct "Hs" as "(_ & Hs & _)".
      iDestruct (list_roots_live with "Hs Hl") as %Hlive.
      iPureIntro. rewrite Hrow. apply ordinary_valid; first done. apply Forall_forall.
      intros y Hy. by apply (proj1 (Forall_forall _ _) Hlive), Hcover. }
    iMod (allocate_row _ _ _ _ _ _ Hfresh Hvalid with "Hs") as "(Hs & Hd & Hr)".
    by iFrame.
  Qed.

  Lemma root_edge γ η w roots x q d y :
    strong_edge (describe d) y ->
    table_store γ η w roots -∗ table_fact γ η x q d ==∗
    table_store γ η w (roots ⊎ {[+ y +]}) ∗ table_fact γ η x q d ∗ root γ y.
  Proof.
    iIntros (Hedge) "(%Hag & Hs & Hrows) [Hobj Hx]".
    iDestruct (object_lookup with "Hs Hobj") as %Hobj.
    iDestruct (store_closed with "Hs") as %Hclosed.
    iMod (root_acquire _ _ _ y (proj1 (Hclosed _ _ Hobj) _ Hedge) with "Hs") as "[Hs Hr]".
    iModIntro. rewrite /table_store /table_fact. by iFrame.
  Qed.

  (* Updating the row and the heap takes the full observation. Any
     incoming roots remain valid. Edge transfers are the caller's job. *)
  Lemma replace_row γ η w roots x old new :
    kind (describe old) = kind (describe new) ->
    class_id (describe old) = class_id (describe new) ->
    record_valid (table_heap w) (describe new) ->
    table_store γ η w roots -∗ table_fact γ η x 1 old ==∗
    table_store γ η (install_row describe w x new) roots ∗ table_fact γ η x 1 new.
  Proof.
    iIntros (Hkind _ Hvalid) "(%Hag & Hs & Hrows) [Hobj Hrow]".
    iDestruct (object_lookup with "Hs Hobj") as %Hx.
    iDestruct "Hs" as "(%Hclosed & %Hlive & Hmap & Hroots)".
    iMod (ghost_map_update new with "Hrows Hrow") as "[Hrows Hrow]".
    iMod (ghost_map_update (Some (describe new)) with "Hmap Hobj") as "[Hmap Hobj]".
    iModIntro. rewrite /table_store /object_store /table_fact /object_fact /=. iFrame.
    iPureIntro. split; first by apply install_agrees. split.
    - by eapply replace_closed.
    - intros y Hy. by apply live_insert, Hlive.
  Qed.

  Lemma delete_row γ η w roots x d :
    x ∉ roots -> no_incoming (table_heap w) x ->
    table_store γ η w roots -∗ table_fact γ η x 1 d ==∗
    table_store γ η (retire_row w x) roots ∗ retired γ x.
  Proof.
    iIntros (Hfree Hedge) "(%Hag & Hs & Hrows) [Hobj Hx]".
    iMod (ghost_map_delete with "Hrows Hx") as "Hrows".
    iMod (object_retire _ _ _ x _ Hfree Hedge with "Hs Hobj") as "[Hs Hdead]".
    iModIntro. rewrite /table_store /=. iFrame. iPureIntro. by apply retire_agrees.
  Qed.
End Table.
