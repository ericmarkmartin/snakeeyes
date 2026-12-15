From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects ObjectTable DescriptorDefs MemberType
  Members MemberStorage.
From SnakeEyes.Iris Require Import Ownership RootList ObjectTable.

Section Members.
  Context {D E : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ Id (instance_fields Id)}.
  Local Notation W := (table_world Id (instance_fields Id)).
  Variable m : member_model W Id Id D E.
  Local Notation store := (table_store describe).
  Local Notation fact := (table_fact describe).
  Implicit Types (w : W) (row : instance_fields Id) (value : option Id).

  Lemma read_object γ η w roots x q row d strict y :
    representation m -> relative d = false -> layout d = Reference strict ->
    cells row !! member_offset d = Some y ->
    store γ η w roots -∗ fact γ η x q row ==∗
    ⌜get m x d w (Returned y) w⌝ ∗ store γ η w (roots ⊎ {[+ y +]}) ∗
    fact γ η x q row ∗ root γ y.
  Proof.
    iIntros (Hrep Hrel Hkind Hcell) "Hs Hrow".
    iDestruct (table_lookup with "Hs Hrow") as %[Hrow _].
    iMod (root_edge _ _ _ _ _ _ _ _ _ (cell_edge _ _ _ Hcell)
      with "Hs Hrow") as "(Hs & Hrow & Hy)".
    iModIntro. iFrame. iPureIntro.
    have Hview := field_view m Hrep _ _ _ _ _ Hkind Hrow. rewrite Hcell in Hview.
    by apply (read_reference _ _ _ _ _ _ _ _ Hrel Hkind Hview).
  Qed.

  (* A member borrows its new value, unlike a stealing sequence setter.
     First turn the old edge, if present, into a temporary root. This is
     sound for deletion, aliasing, and a field pointing back to x. *)
  Lemma replace_object γ η w roots x row d strict value :
    let old := cells row !! member_offset d in
    let row' := update row (member_offset d) value in
    let mid := install_row describe w x row' in
    representation m -> writable d strict old value ->
    store γ η w roots -∗ fact γ η x 1 row -∗ list_roots γ (option_list value) ==∗
    store γ η mid (roots ⊎ list_to_set_disj (option_list old)) ∗
    fact γ η x 1 row' ∗ list_roots γ (option_list value) ∗ list_roots γ (option_list old) ∗
    ⌜view m mid x d = Some (ObjectField value) ∧
      (∀ i, member_offset d ≠ i -> cells row' !! i = cells row !! i) ∧
      (∀ after, finish m old mid after -> set m x d value w (Returned tt) after)⌝.
  Proof.
    iIntros (old row' mid Hrep Hok) "Hs Hrow Hvalue".
    iDestruct (table_lookup with "Hs Hrow") as %[Hrow Hx].
    iDestruct "Hs" as "(%Hag & Hs & Hmap)".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iDestruct (list_roots_live with "Hs Hvalue") as %Hvalues.
    have Hlive : ∀ y, value = Some y -> live (table_heap w) y.
    { intros y Hy. rewrite Hy in Hvalues. by inversion Hvalues. }
    have Hvalid := updated_valid _ _ (member_offset d) _ (Hclosed _ _ Hx) Hlive.
    iMod (acquire_list_roots γ (table_heap w) roots (option_list old) with "Hs") as "[Hs Hold]".
    { rewrite /old. destruct (cells _ !! _) as [y|] eqn:Hy; last by constructor.
      constructor; last by constructor. apply (proj1 (Hclosed _ _ Hx)).
      by eapply cell_edge. }
    iMod (replace_row describe γ η w _ x row row' eq_refl eq_refl Hvalid
      with "[Hs Hmap] Hrow") as "[Hs Hrow]".
    { rewrite /table_store. by iFrame. }
    iModIntro. iFrame. iPureIntro.
    destruct (stored_reference m _ _ _ _ strict _ Hrep Hrow Hok Hlive) as [Hview Hstep].
    split; first done. split; last done. by apply preserves_other.
  Qed.
End Members.
