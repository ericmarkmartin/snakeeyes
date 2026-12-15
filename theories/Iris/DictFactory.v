From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed SequenceStorage
  DictWalk DictStorage GraphExtension ContainerAllocation ContainerPlan.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage DictStorage Realization.
From SnakeEyes.Iris Require Import Effects Loan ObjectCall Publication RealizeEffects
  RealizePublication GraphHandles GraphIndicator GraphRoots GraphReplies CountedGraph
  DictionaryState DictionaryCount ContainerAllocation.
From SnakeEyes.Runtime Require Import Collections DictFactory.
From SnakeEyes.Iris Require Import Argument Collections ContainerPlan.

Section Bindings.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Local Notation state := (dictionary_world Id).
  Local Notation graph w := (sequence_heap (sequence_part w)).
  Variable p : config Id.
  Local Notation target := (candidate p).
  Local Notation failed := (memory_error p).
  Local Notation receiver := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation world := (runtime γ η κ δ failed).
  Local Notation exact := (count γ η κ δ failed).
  Local Notation allocate := (entry γ η κ δ failed (describe p)).
  Local Notation table xs := (dictionary_fact γ κ target 1 (fresh_header p) xs).

  Definition make := reindex_binding allocate (λ _ : unit, None).
  Definition copy := reindex_binding allocate Some.

  Lemma realize_make : realizable make.
  Proof. apply realize_reindex, realize_entry. Qed.
  Lemma realize_copy : realizable copy.
  Proof. apply realize_reindex, realize_entry. Qed.

  Lemma make_ok : ⊢ dict_new_spec (model p) world make.
  Proof.
    iIntros "!>" (w) "Hw".
    iPoseProof (run_entry γ η κ δ failed (describe p) None w with "Hw") as "H".
    iApply (run_wand allocate with "H"). iIntros (r) "H".
    iDestruct "H" as (next Hout) "H". iExists next. iFrame.
    iPureIntro. by apply new_at.
  Qed.

  Lemma copy_ok : ⊢ collect_spec (model p) world receiver DictCopy copy.
  Proof.
    iIntros "!>" (h x w _) "[-> Hx] Hw".
    iPoseProof (run_entry γ η κ δ failed (describe p) (Some x) w with "Hw") as "H".
    iApply (run_wand allocate with "H"). iIntros (r) "H".
    iDestruct "H" as (next Hout) "[_ Hw]". iExists next.
    iSplit; first by iPureIntro; apply copy_at. by iFrame.
  Qed.

  (* The new dictionary comes with a separate exclusive table record.
     The copied rows still refer to the original keys and values. *)
  Lemma make_table w rs :
    graph w !! target = None -> is_class (graph w) (dict_class p) ->
    exact w rs None ==∗
    table [] ∗ hold target ∗ exact (install_rows p w []) (rs ⊎ {[+ target +]}) None.
  Proof.
    iIntros (Hfresh Hclass) "Hw".
    have Hlive : items_live (sequence_part w) (cell_refs []) by intros y Hy; inversion Hy.
    iMod (success γ η κ δ failed (describe p) None w rs (blueprint p []) _
      eq_refl (ready_rows p w [] Hfresh Hclass Hlive) with "Hw") as "(Hfacts & Hr & Hw)".
    iModIntro. iFrame "Hr Hw". by rewrite /shapes /jobs /= right_id.
  Qed.

  Lemma copy_table w rs x q h xs :
    graph w !! target = None -> is_class (graph w) (dict_class p) ->
    hold x -∗ dictionary_fact γ κ x q h xs -∗ exact w rs None ==∗
    hold x ∗ dictionary_fact γ κ x q h xs ∗ table (compact xs) ∗ hold target ∗
    exact (install_rows p w (compact xs)) (rs ⊎ {[+ target +]}) None.
  Proof.
    iIntros (Hfresh Hclass) "Hx Hd Hw".
    iDestruct (closed with "Hw") as %Hclosed.
    iAssert ⌜dict_consistent w ∧ stored_cells w x = Some xs⌝%I as %[Hdict Hxs].
    { iEval (rewrite /count storage) in "Hw". iDestruct "Hw" as "[Hs _]".
      iDestruct (dictionary_positions with "Hs Hd") as %[Hxs _].
      iDestruct "Hs" as "(_ & _ & %Hdict)". done. }
    destruct (ready_copy p w x xs Hclosed Hdict Hfresh Hclass Hxs) as [Hdesc Hready].
    iMod (success γ η κ δ failed (describe p) (Some x) w rs _ _ Hdesc Hready with "Hw")
      as "(Hfacts & Hr & Hw)".
    iModIntro. iFrame "Hx Hd Hr Hw". by rewrite /shapes /jobs /= right_id.
  Qed.

  Lemma no_capacity w rs (src : option Id) :
    graph w !! target ≠ None -> exact w rs None ==∗ exact w rs (Some failed) ∗
      ⌜reserve p w src = Raised failed ∧ finish p w src = w⌝.
  Proof.
    iIntros (Hused) "Hw". have Hnone := DictFactory.occupied p w src Hused.
    iMod (ContainerPlan.exhausted γ η κ δ failed (describe p) src w rs Hnone
      with "Hw") as "Hw". iModIntro. iFrame. iPureIntro.
    exact (Runtime.ContainerPlan.exhausted (describe p) failed w src Hnone).
  Qed.
End Bindings.
