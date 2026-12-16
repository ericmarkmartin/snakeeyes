From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Indexed Construction SequenceStorage
  BuilderProfile TuplePack Packing.
From SnakeEyes.Iris Require Import Contract Ownership ArgumentList RootList Array SequenceStorage
  GraphHandles GraphRoots BuilderState BuilderArray PackState PackExecution.

Section Queries.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty : Id.
  Local Notation state := (packing_state policy γ η ρ empty).
  Local Notation runtime := (builder_runtime policy γ η ρ).
  Local Notation view := (arrays (builder_model policy)).
  Local Notation receiver := (graph_handle γ).
  Local Notation model := (storage_packing (builder_effects policy) empty).
  Local Notation hold := (root γ).

  Lemma cached w : state w None ==∗ state w None ∗ hold empty.
  Proof.
    iIntros "Hw".
    iMod (pack_execution policy γ η ρ empty [] [] w (covers_self _) with "[] Hw")
      as "(_ & _ & Hw & Hroot)"; first by rewrite /list_roots big_sepL_nil.
    iModIntro. iSplitL "Hw"; done.
  Qed.

  Lemma allocation_error items loans w :
    items ≠ [] -> over_budget policy items = true -> covers loans items ->
    list_roots γ loans -∗ state w None ==∗
    list_roots γ loans ∗ state w (Some (build_fault policy AllocationFailed)).
  Proof.
    iIntros (Hne Hover Hcover) "Hl Hw".
    iMod (pack_execution policy γ η ρ empty items loans w Hcover with "Hl Hw")
      as "(_ & $ & Hw & _)".
    destruct items; first done. iEval (rewrite /predict Hover) in "Hw". by iFrame.
  Qed.

  Lemma release_inputs loans w :
    list_roots γ loans -∗ state w None ==∗ state w None.
  Proof.
    iIntros "Hl [Hw Hcache]". iDestruct "Hw" as (rs) "((%Hc & Hs & Hmap) & Hr)".
    iMod (release_list_roots with "Hs Hl") as "Hs".
    iModIntro. iFrame "Hcache". iExists _. by iFrame.
  Qed.

  Lemma promote_slot items w x n y :
    contents view TuplePayload w x = Some items -> at_index items n = Some y ->
    state w None -∗ hold x ==∗ state w None ∗ hold x ∗ hold y.
  Proof.
    iIntros (Hitems Hindex) "[Hw Hcache] Hx".
    iPoseProof (builder_read_spec policy γ η ρ TuplePayload) as "#Hget".
    iPoseProof (run_hit view runtime receiver receiver (@eq Z) (@eq (option Id))
      (λ w, live (sequence_heap w)) (λ _ : sequence_world Id, @id Id) TuplePayload true
      (builder_read policy γ η ρ TuplePayload) x n items x w n y eq_refl Hitems Hindex
      with "Hget [Hx] Hw") as "H"; first by iFrame.
    iMod (realize_builder_read policy γ η ρ TuplePayload (x,n) _
      with "H") as (r) "([_ Hx] & [_ Hr] & Hw)".
    iDestruct "Hr" as (p) "[_ [_ Hy]]". by iFrame.
  Qed.

  (* Relinquish all input roots, then acquire an independent root from
     an initialized tuple edge before releasing the tuple itself. *)
  Theorem project_packed items loans w n y :
    items ≠ [] -> over_budget policy items = false -> covers loans items ->
    at_index items n = Some y ->
    list_roots γ loans -∗ state w None ==∗ state (assembled policy items w) None ∗ hold y.
  Proof.
    iIntros (Hne Hover Hcover Hindex) "Hl Hw".
    iMod (pack_execution policy γ η ρ empty items loans w Hcover with "Hl Hw")
      as "(%Hstep & Hl & Hw & Htuple)".
    have Hanswer : predict policy empty items w = (Returned (fresh_sequence w),assembled policy items w).
    { destruct items; first done. by rewrite /predict Hover. }
    rewrite Hanswer in Hstep. iEval (rewrite Hanswer) in "Hw". iEval (rewrite Hanswer) in "Htuple".
    have Hitems := packed_contents model items w _ _ Hstep.
    iMod (release_inputs with "Hl Hw") as "Hw".
    iMod (promote_slot _ _ _ _ _ Hitems Hindex with "Hw Htuple") as "([Hw Hcache] & Hx & $)".
    iPoseProof (run_builder_drop policy γ η ρ _ _ (Some (fresh_sequence w))
      with "Hx Hw") as "H".
    iMod (realize_drop γ _ _ with "H") as (_) "Hw". by iFrame.
  Qed.
End Queries.
