From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction SequenceStorage BuilderProfile.
From SnakeEyes.Iris Require Import Contract Ownership Construction SequenceStorage
  GraphHandles GraphIndicator BuilderState Loan Realization StorageRead.

Section Fill.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation model := (builder_model policy).
  Local Notation state := (builder_runtime policy γ η ρ).
  Local Notation handle := (graph_handle γ).
  Local Notation store := (sequence_store γ η).
  Local Notation private := (private_payload γ η).
  Implicit Types (family : array_kind).
  Local Notation status := (api_result unit Id).

  (* The commit transfers the incoming root into a graph edge and
     supplies the displaced reference to the release operation. *)
  Definition commit_slot family header slots old x n y
      (Φ : status -> iProp Σ) : iProp Σ :=
    let updated := replace_at slots n (Some y) in
    (∃ w rs, ⌜at_index slots n = Some old⌝ ∗ store w rs ∗
      builder γ η x header family slots ∗ root γ y ∗
      (store (put_payload w x header (PrivateSlots family updated)) (exchanged rs y old) -∗
        builder γ η x header family updated -∗ previous_root γ old -∗
        run (graph_drop γ) old (λ _, Φ (Returned tt))))%I.

  Definition refuse_slot why y (Φ : status -> iProp Σ) :=
    let e := build_fault policy why in
    run (graph_drop γ) (Some y) (λ _,
      run (graph_raise γ ρ) (Some e) (λ _, Φ (Raised e))).

  Definition execute_fill family : binding Σ (slot_plan Id) status.
  Proof.
    refine {| run := λ plan Φ, match plan with
      | StoreSlot header slots old x n y => commit_slot family header slots old x n y Φ
      | RefuseSlot why y => refuse_slot why y Φ
      end |}.
    iIntros ([header slots old x n y|why y] Φ Ψ) "H Hk".
    - iDestruct "H" as (w rs) "(%Hi & Hs & Hb & Hy & H)".
      iExists w, rs. iFrame. iSplit; first done. iIntros "Hs Hb Hold".
      iPoseProof ("H" with "Hs Hb Hold") as "H".
      iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
    - iApply (run_wand (graph_drop γ) with "H"). iIntros (_) "H".
      iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_execute_fill family : realizable (execute_fill family).
  Proof.
    iIntros ([header slots old x n y|why y] Φ) "H".
    - iDestruct "H" as (w rs) "(%Hi & Hs & Hb & Hy & Hk)".
      iMod (fill_builder (builder_effects policy) γ η w rs x header family slots n y old
        Hi with "Hs Hb Hy") as "(Hs & Hb & Hold & _)".
      iPoseProof ("Hk" with "Hs Hb Hold") as "H".
      iMod (realize_drop γ old _ with "H") as (_) "H". by iExists (Returned tt).
    - iMod (realize_drop γ (Some y) _ with "H") as (_) "H".
      iMod (realize_raise γ ρ (Some (build_fault policy why)) _ with "H") as (_) "H".
      by iExists (Raised (build_fault policy why)).
  Qed.

  Definition builder_fill family :=
    loan_binding (storage_read state (inspect_fill family)) (execute_fill family).

  Lemma realize_builder_fill family : realizable (builder_fill family).
  Proof. apply realize_loan; [apply realize_storage_read|apply realize_execute_fill]. Qed.

  Lemma run_refuse_slot family why y w :
    root γ y -∗ state w None -∗
    run (execute_fill family) (RefuseSlot why y) (λ out,
      ⌜out = Raised (build_fault policy why)⌝ ∗ state w (Some (build_fault policy why)))%I.
  Proof.
    iIntros "Hy Hw".
    iPoseProof (run_builder_drop policy γ η ρ w None (Some y) with "Hy Hw") as "H".
    iApply (run_wand (graph_drop γ) with "H"). iIntros (_) "Hw".
    iPoseProof (run_build_failure policy γ η ρ w why with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "Hw". by iFrame.
  Qed.

  Lemma run_commit_slot family header slots old x n y w :
    at_index slots n = Some old ->
    builder γ η x header family slots -∗ root γ y -∗ state w None -∗
    run (execute_fill family) (StoreSlot header slots old x n y) (λ out,
      let updated := replace_at slots n (Some y) in
      let after := put_payload w x header (PrivateSlots family updated) in
      ⌜out = Returned tt⌝ ∗ builder γ η x header family updated ∗ state after None)%I.
  Proof.
    iIntros (Hi) "Hb Hy Hw". iDestruct "Hw" as (rs) "[Hs Hr]".
    iExists w, rs. iFrame "Hs Hb Hy". iSplit; first done. iIntros "Hs Hb Hold".
    iPoseProof (run_builder_drop policy γ η ρ
      (put_payload w x header (PrivateSlots family (replace_at slots n (Some y)))) None old with "[Hold] [Hs Hr]") as "H".
    { by destruct old. }
    { iExists _. by iFrame. }
    iApply (run_wand with "H"). iIntros (_) "Hw". by iFrame.
  Qed.
  Lemma row_for_install family x header slots w y n :
    builder γ η x header family slots -∗ root γ y -∗ state w None -∗
    ⌜payloads w !! x = Some (header, PrivateSlots family slots) ∧
      slots_live w (replace_at slots n (Some y))⌝.
  Proof.
    iIntros "[_ Hd] Hy Hw". iDestruct "Hw" as (rs) "[Hs _]".
    iDestruct (payload_lookup with "Hs Hd") as %Hrow.
    iDestruct (payload_live with "Hs Hd") as %Hslots.
    iDestruct (sequence_root_live with "Hs Hy") as %Hy.
    iPureIntro. split; first done. by apply updated_slots_live.
  Qed.

  Lemma builder_fill_spec family :
    ⊢ fill_spec model state (@eq Z) handle private family (builder_fill family).
  Proof.
    iIntros "!>" (p i q x slots n y w ->) "[-> Hb] [-> Hy] Hw".
    iDestruct "Hb" as (header) "Hb".
    iDestruct (row_for_install family x header slots w y n with "Hb Hy Hw") as %[Hrow Hlive].
    iApply (run_storage_read state (inspect_fill family) _ _ _ _ _
      (inspect_private family w x header slots n y Hrow) with "Hw").
    iIntros "Hw". rewrite /private_plan. destruct (at_index slots n) as [old|] eqn:Hi.
    - iPoseProof (run_commit_slot family header slots old x n y w Hi with "Hb Hy Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "(-> & Hb & Hw)".
      set updated := replace_at slots n (Some y).
      iExists updated, (put_payload w x header (PrivateSlots family updated)). iSplit.
      { iPureIntro. exact (install_before_release (builder_effects policy)
          w x header family slots n old y Hrow Hi Hlive _ (old_dropped policy old _)). }
      iFrame "Hw". iSplit; first done. iExists header. done.
    - iPoseProof (run_refuse_slot family InvalidSlot y w with "Hy Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "[-> Hw]".
      iExists slots, w. iSplit; first by iPureIntro; apply slot_rejected.
      iFrame "Hw". iSplit; first done. iExists header. done.
  Qed.

  Lemma builder_shared_spec :
    ⊢ shared_tuple_spec model state (@eq Z) handle handle (builder_fill TuplePayload).
  Proof.
    iIntros "!>" (p i q x n y w -> Hshared) "[-> Hx] [-> Hy] Hw".
    iApply (run_storage_read state (inspect_fill TuplePayload) _ _ _ _ _
      (inspect_shared policy w x n y Hshared) with "Hw").
    iIntros "Hw". iPoseProof (run_refuse_slot TuplePayload SharedTuple y w with "Hy Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "[-> Hw]".
    iSplitL "Hx"; first by iFrame. iExists (build_fault policy SharedTuple), w.
    iFrame. iPureIntro. split; [done|apply shared_rejected].
  Qed.
End Fill.
