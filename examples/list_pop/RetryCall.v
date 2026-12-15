From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result Slices Length Effects.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Size.
From SnakeEyes.CPython Require Import ReservePool ListRuntime NoMemoryGuard GCTrackFrame ReserveState
  ReserveHeap ListRegion ReserveFields CountWord.
From SnakeEyes.Palladium Require Import Language ListPop PopPosition PopPositionCases
  ErrorMapping UpdateTrace ForeignMeasurement RetryOnce Replay ForeignReplay.
From SnakeEyes.Examples.ListPop Require Import Code ReadBounds Operation Hit Protected UseResult
  MeasuredMethod CPythonSlice Fallible ReserveModel ResizeTrace ResizeMethod Method ClearReserve RetryService.

Section History.
  Context `{Countable Id}.
  Variable interp : loc.
  Variable effects : sequence_effects Id loc.
  Variable base : slice_model (sequence_world Id) Id loc.
  Variable x y : Id.
  Variable pre post : list Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Variable n : Z.
  Local Notation model := (reserve_slices interp effects base).
  Local Notation release := (λ z (_ : option loc), on_item_release effects z).
  Local Notation items := (pre ++ y :: post)%list.
  Local Notation i := (pop_index (length items) n).
  Local Notation changed := (changed_world x header pre post w).
  Hypothesis Hrow : payloads w !! x = Some (header, Published ListPayload items).
  Hypothesis Hprotected : ∀ before after, on_item_release effects y before after -> after = before.
  Hypothesis Hindex : i = Z.of_nat (length pre).
  Local Notation read := (read_selected model).
  Local Notation change := (delete_selected model release).
  Local Notation failure := (λ e, ∃ pool, e = selected_error interp pool).
  Local Notation first := (retry_once (deletion_attempt interp effects base x n) discard_error).

  Lemma no_first_miss e mid : read n x w (Raised e) mid -> False.
  Proof.
    have Hitems := position_contents interp effects base x y pre post header w Hrow.
    rewrite (selected_read model x n w items Hitems) Hindex.
    intros Hread. by destruct (read_position_hit interp effects base x y pre post header w
      Hrow _ _ Hread).
  Qed.

  Local Lemma attempt_shape k r mid :
    update_trace (read n x) (λ _ : Id, change n x) w k r mid ->
    attempt_exit w y changed failure k r mid.
  Proof.
    intros Htrace. destruct (position_trace interp effects base x y pre post header w Hrow
      Hprotected n Hindex k r mid Htrace) as [Hok|(pool & -> & -> & ->)]; first by left.
    right. exists (selected_error interp pool). split; last done. by exists pool.
  Qed.

  Context {Slot : Type}.
  Variable lookup : sequence_world Id -> Id -> option Slot.
  Variable missing : Id -> sequence_world Id -> loc -> sequence_world Id -> Prop.
  Variable invoke : Slot -> Id -> effect (sequence_world Id) (length_value (max_int ssize_t)) loc.
  Variable fn : Slot.
  Variable identify : sequence_world Id -> loc -> Id.
  Variable exception : sequence_world Id -> Id -> Prop.
  Local Notation run := (replay_measurement identify (max_int ssize_t) lookup missing invoke
    change read exception n x w).

  (* The terminal branch and observed world remain explicit even if
     failure of the second splice and an exception from the first
     measurement have identical handles and step counts. *)
  Theorem retry_visit out after :
    lookup changed y = Some fn ->
    measured_effect release lookup missing invoke first w out after ->
    (∃ pool, let e := selected_error interp pool in
       out = Raised e ∧ after = w ∧ run 6 (Raised (identify w e)) w) ∨
    (∃ count, (count = 6%nat ∨ count = 9%nat) ∧ invoke fn y changed out after ∧
       run count (length_result (identify_result identify after out)) after).
  Proof.
    intros Hknown Hfirst.
    apply (replay_measure_exact _ lookup missing invoke change read release n x w
      no_first_miss) in Hfirst as (count & seen & Htrace).
    have Hrun := observe_replay identify _ lookup missing invoke change read exception release n x w
      no_first_miss count out seen after Htrace.
    destruct Htrace as (steps & r & mid & Hbody & Hnext).
    apply (replay_outcomes _ _ w y changed failure attempt_shape) in Hbody as
      [(-> & -> & ->)|(e & _ & [(-> & -> & ->)|(last & [pool ->] & -> & -> & ->)])].
    - destruct Hnext as (-> & Hcall & Hdrop). apply Hprotected in Hdrop. subst after.
      right. exists 6%nat. split; first by left. split; last done. by eapply known_slot.
    - destruct Hnext as (-> & Hcall & Hdrop). apply Hprotected in Hdrop. subst after.
      right. exists 9%nat. split; first by right. split; last done. by eapply known_slot.
    - destruct Hnext as (-> & -> & -> & ->). left. by exists pool.
  Qed.
End History.

Section Measured.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable o : oom_env.
  Variable g : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation reserve := (reserve_heap o g d t interp cls mt).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable effects : sequence_effects Id loc.
  Variable base : slice_model (sequence_world Id) Id loc.
  Variable x y : Id.
  Variable pre post : list Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Variable n : Z.
  Local Notation items := (pre ++ y :: post)%list.
  Local Notation i := (pop_index (length items) n).
  Local Notation changed := (changed_world x header pre post w).
  Local Notation owned := (tested_reference γ ptr).
  Local Notation protected := (protected_effects outside effects).
  Local Notation model := (reserve_slices interp protected base).
  Local Notation release := (λ z (_ : option loc), on_item_release protected z).
  Local Notation program := (hit_program token γ η ptr outside resident o g d t interp cls mt effects).
  Variable identify : sequence_world Id -> loc -> Id.
  Variable exception : sequence_world Id -> Id -> Prop.

  Context {Slot : Type}.
  Variable lookup : sequence_world Id -> Id -> option Slot.
  Variable missing : Id -> sequence_world Id -> loc -> sequence_world Id -> Prop.
  Variable invoke : Slot -> Id -> effect (sequence_world Id) (length_value (max_int ssize_t)) loc.
  Variable fn : Slot.
  Local Notation run := (replay_measurement identify (max_int ssize_t) lookup missing invoke
    (delete_selected model release) (read_selected model) exception n x w).
  Local Notation high := (upper_half (last_resort interp)).
  Local Notation first := (retry_once (deletion_attempt interp protected base x n) discard_error).

  Definition observed_retry p v : iProp Σ :=
    (receiver p x ∗ high ∗
      ((∃ pool, let e := selected_error interp pool in
        ⌜val_to_Z v ssize_t = Some (-1)%Z⌝ ∗
        ⌜run 6 (Raised (identify w e)) w⌝ ∗ runtime w (Some e)) ∨
       (∃ count out after, ⌜count = 6%nat ∨ count = 9%nat⌝ ∗ ⌜size_encoding v out⌝ ∗
        ⌜invoke fn y changed out after⌝ ∗
        ⌜run count (length_result (identify_result identify after out)) after⌝ ∗
        runtime after (Effects.pending out))))%I.

  Theorem wp_retry_call client retry clear pop measure dec p iv :
    signed_blocks token -> (∀ z s, on_item_release effects z s s) ->
    (0 < outside y)%nat -> payloads w !! x = Some (header, Published ListPayload items) ->
    i = Z.of_nat (length pre) -> lookup changed y = Some fn ->
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_retry_length measure dec retry) -∗
    fntbl_entry retry (impl_client_retry_pop clear pop) -∗
    reserve_clear_entries o g d t interp cls mt clear -∗ program pop dec -∗
    measure_on runtime owned lookup missing invoke (popped y w changed) w measure -∗
    receiver p x -∗ runtime w None -∗ high -∗
    WP call_index client p iv {{ observed_retry p }}.
  Proof.
    iIntros (Hsigned Hsame Hpositive Hrow Hindex Hslot Hi)
      "Hclient Hretry Hclear Hprog Hmeasure Hp Hw Hhigh".
    iPoseProof (protect_hit_program with "Hprog") as "Hprog".
    have Hstable : ∀ before after, on_item_release protected y before after -> after = before
      by intros before after [_ Hrelease]; apply Hrelease.
    have Hsame' : ∀ z s, on_item_release protected z s s.
    { intros z s. split; first by apply Hsame. done. }
    iDestruct (wp_retry_service token γ η ptr outside resident o g d t interp cls mt protected
      base x y pre post header w n retry clear pop dec p iv Hsigned Hsame' Hstable Hrow Hindex Hi
      with "Hretry Hclear Hprog Hp Hw Hhigh") as "[Hdec Hretry]".
    iPoseProof (wp_use_result runtime owned release lookup missing invoke first w
      client retry measure dec p iv n (receiver p x ∗ high)%I Hi
      with "Hclient [Hmeasure] Hdec [] [Hretry]") as "H".
    { iIntros (h z mid Hfirst) "Hz Hw".
      destruct (retry_selects interp protected base x n y pre post header w Hrow Hstable
        Hindex z mid Hfirst) as [-> ->].
      by iApply ("Hmeasure" with "[//] Hz Hw"). }
    { by iApply test_counted. }
    { iApply (wp_wand with "Hretry"). by iIntros (?) "($ & $ & $)". }
    iApply (wp_wand with "H"). iIntros (v) "[[$ $] H]".
    iDestruct "H" as (out after Hv Hrun) "Hw".
    destruct (retry_visit interp protected base x y pre post header w n Hrow Hstable Hindex
      lookup missing invoke fn identify exception out after Hslot Hrun)
      as [(pool & Hout & Hafter & Hrun')|(count & Hcount & Hinvoke & Hrun')].
    - subst out after. iLeft. iExists pool. by iFrame.
    - iRight. iExists count, out, after. by iFrame.
  Qed.
End Measured.
