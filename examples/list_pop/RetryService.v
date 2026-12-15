From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result Slices.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Reference Exception.
From SnakeEyes.CPython Require Import ListRuntime NoMemoryGuard GCTrackFrame ReserveState
  ReserveFields ReserveHeap ListRegion CountWord.
From SnakeEyes.Palladium Require Import ListPop PopPosition PopPositionCases UpdateTrace RetryOnce.
From SnakeEyes.Examples.ListPop Require Import Code ReadBounds Linked Method Operation MeasuredMethod
  CPythonSlice Fallible ReserveModel ResizeTrace Retry ClearReserve.

Section Recovery.
  Context `{Countable Id}.
  Variable interp : loc.
  Variable effects : sequence_effects Id loc.
  Variable base : slice_model (sequence_world Id) Id loc.
  Local Notation model := (reserve_slices interp effects base).
  Local Notation release := (λ z (_ : option loc), on_item_release effects z).
  Variable x : Id.
  Variable n : Z.

  Definition deletion_attempt :=
    update_result (read_selected model n x) (λ _ : Id, delete_selected model release n x).

  Definition discard_error (_ : loc) (before after : sequence_world Id) := after = before.

  Variable y : Id.
  Variable pre post : list Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Local Notation items := (pre ++ y :: post)%list.
  Local Notation i := (pop_index (length items) n).
  Hypothesis Hrow : payloads w !! x = Some (header, Published ListPayload items).
  Hypothesis Hprotected : ∀ before after, on_item_release effects y before after -> after = before.
  Hypothesis Hindex : i = Z.of_nat (length pre).
  Local Notation classify :=
    (position_trace interp effects base x y pre post header w Hrow Hprotected n Hindex).

  Lemma recovery_preserves_row fresh :
    recovered_state deletion_attempt discard_error w fresh -> fresh = w.
  Proof.
    intros (e & mid & Hrun & ->). apply update_erase in Hrun as (steps & Htrace).
    destruct (classify _ _ _ Htrace) as [(_ & Hbad & _)|(pool & _ & _ & Hafter)]; done.
  Qed.

  Lemma retry_selects z mid :
    retry_once deletion_attempt discard_error w (Returned z) mid ->
    z = y ∧ mid = changed_world x header pre post w.
  Proof.
    intros Hrun. apply (retry_restored _ _ w recovery_preserves_row) in Hrun.
    apply update_erase in Hrun as (steps & Htrace).
    destruct (classify _ _ _ Htrace) as [(_ & [= ->] & ->)|(pool & _ & Hbad & _)]; done.
  Qed.
End Recovery.

Section Service.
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
  Local Notation high := (upper_half (last_resort interp)).

  Definition retry_heap w err : iProp Σ := (runtime w err ∗ high)%I.

  Lemma wp_clear_for_retry api :
    reserve_clear_entries o g d t interp cls mt api -∗
    clear_spec retry_heap discard_error api.
  Proof.
    iIntros "Hentries".
    iPoseProof (wp_reserve_clear with "Hentries") as "#Hclear".
    iIntros "!>" (w err) "[Hw Hhigh]".
    iDestruct "Hw" as (roots pool Hr) "(Hs & Hcounts & Hupper & Hrows & Hreserve)".
    iPoseProof ("Hclear" $! pool err with "[$Hreserve $Hhigh]") as "H".
    iApply (wp_wand with "H"). iIntros (_) "H". iDestruct "H" as (fresh _) "[Hreserve Hhigh]".
    iExists w. iSplit; first by iPureIntro; destruct err.
    iFrame "Hhigh". iExists roots, fresh. by iFrame.
  Qed.

  Variable effects : sequence_effects Id loc.
  Variable base : slice_model (sequence_world Id) Id loc.
  Variable x y : Id.
  Variable pre post : list Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Variable n : Z.
  Local Notation items := (pre ++ y :: post)%list.
  Local Notation i := (pop_index (length items) n).
  Local Notation owned := (tested_reference γ ptr).
  Local Notation model := (reserve_slices interp effects base).
  Local Notation release := (λ z (_ : option loc), on_item_release effects z).
  Local Notation program := (hit_program token γ η ptr outside resident o g d t interp cls mt effects).
  Local Notation attempt := (deletion_attempt interp effects base x n).

  (* The physical error reserve may change between attempts. The object
     graph is restored on a failed splice under the protected-release
     hypothesis, which re-establishes the hit for the second read. *)
  Theorem wp_retry_service client clear pop dec p iv :
    signed_blocks token -> (∀ z s, on_item_release effects z s s) ->
    (∀ before after, on_item_release effects y before after -> after = before) ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    i = Z.of_nat (length pre) -> val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_retry_pop clear pop) -∗
    reserve_clear_entries o g d t interp cls mt clear -∗ program pop dec -∗
    receiver p x -∗ runtime w None -∗ high -∗
    decref_spec runtime owned release dec ∗
    WP call_index client p iv {{ v, high ∗ receiver p x ∗ object_post runtime owned
      (retry_once attempt discard_error w) v }}.
  Proof.
    iIntros (Hsigned Hsame Hprotected Hrow Hindex Hi) "Hfn Hclear #Hprog Hp Hw Hhigh".
    have Hprofile : deletion_profile token interp effects model by apply reserve_profile.
    have Hitems : storage_contents ListPayload w x = Some items
      by rewrite /storage_contents Hrow /= initialized_full.
    have Hhit : at_index items i = Some y by rewrite Hindex position_index.
    iSplitR "Hfn Hclear Hp Hw Hhigh".
    { iDestruct "Hprog" as (get splice size) "(_ & _ & Hdelete)".
      iDestruct (installed_deletion token γ η ptr outside resident o g d t interp cls mt effects
        model splice dec Hprofile with "Hdelete") as "[Hcleanup _]".
      by iApply (linked_cleanup token γ η ptr outside resident reserve effects dec Hsame
        with "Hcleanup"). }
    iPoseProof (wp_clear_for_retry with "Hclear") as "#HclearAPI".
    iAssert (attempts retry_heap owned attempt discard_error pop p iv w (receiver p x))
      with "[]" as "#Hattempts".
    { iIntros "!>" (fresh Hfresh) "Hp [Hw Hhigh]".
      have -> : fresh = w.
      { destruct Hfresh as [Hfresh|Hfresh]; first done.
        exact (recovery_preserves_row interp effects base x n y pre post header w
          Hrow Hprotected Hindex fresh Hfresh). }
      iDestruct (wp_fallible_pop token γ η ptr outside resident o g d t interp cls mt effects
        model Hprofile n x y items w Hitems Hhit pop dec p iv Hi with "Hprog Hp Hw") as "[_ Hpop]".
      iApply (wp_wand with "Hpop"). iIntros (v) "[$ H]".
      iDestruct "H" as (out after Hrun) "H". iExists out, after. iSplit.
      - iPureIntro. by apply (first_selected model release x n w items Hitems).
      - destruct out; iDestruct "H" as "[Hres Hw]"; rewrite /new_ref_result /= /retry_heap; iFrame. }
    iPoseProof (wp_retry_at retry_heap owned attempt discard_error pop p iv w (receiver p x)
      client clear n Hi with "Hfn Hattempts HclearAPI [] Hp [$Hw $Hhigh]") as "H";
      first by iApply test_counted.
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hrun) "H".
    iAssert (high ∗ new_ref_result runtime owned out after v)%I with "[H]" as "[$ H]".
    { destruct out; iDestruct "H" as "[Hres [Hw $]]"; rewrite /new_ref_result /=; iFrame. }
    iExists out, after. by iFrame.
  Qed.
End Service.
