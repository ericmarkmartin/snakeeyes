From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Truth.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Length Select SelectReport
  SeparateTruth TruthPriorityRun.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import TruthDispatch ListCells.
From SnakeEyes.Examples.Length Require Import PairedSelection SelectionDispatch SelectionCounts
  TruthFields TruthCallback TruthMapping.

(* The truth test reads the inherited stored count. Both operands
   stay borrowed and the chosen operand obtains one additional root.
   Ordinary length dispatch is unconstrained and never invoked. *)
Section Read.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable fault x y : Id.
  Variable w : sequence_state Id.
  Variable hd : sequence_header Id.
  Variable items : list Id.
  Variable tests : gmap Id length_slot.
  Variable env : truth_symbols.
  Variable t : loc.
  Variable tables : table_kind -> loc.
  Variable mp : addr.
  Variable sq : option addr.
  Variable k l : Z.
  Variable how : connect.
  Local Notation p := (ptr x).
  Local Notation q := (ptr y).
  Local Notation n := (Z.of_nat (length items)).
  Local Notation b := (negb (Z.eqb n 0)).
  Local Notation z := (selected_identity how x y b).
  Local Notation limit := (max_int ssize_t).
  Local Notation model := (sequence_model limit fault).
  Local Notation ask := (separate_question limit fault tests).
  Local Notation core := (graph_runtime objects γ id (sequence_extra fault γ η)).
  Local Notation view := (truth_fields env p t tables (mapping_targets mp sq)).
  Local Notation row fraction := (published γ η x fraction hd ListPayload items).

  Definition read_operand_post fraction v :=
    (⌜v = val_of_loc (ptr z) ∧ selected_run model ask [y;x] (short_circuit how tt)
       w 3 (Returned z) w⌝ ∗
      view ∗ list_size_cell p n ∗ promoted_counts p q k l (ptr z) ∗
      core w None ∗ row fraction ∗ list_roots γ [y;x] ∗ root γ z)%I.

  Theorem wp_read_operand fraction client test promote helpers :
    ordinary_pointer env p -> tests !! sequence_class hd = Some StoredLength ->
    0 < k -> 0 < l ->
    select_entry how client test promote -∗ mapping_entries env mp test helpers -∗
    promote_code promote -∗ view -∗ list_size_cell p n -∗ operand_counts p q k l -∗
    core w None -∗ row fraction -∗ list_roots γ [y;x] -∗
    WP call_pair client p q {{ read_operand_post fraction }}.
  Proof.
    iIntros (Hordinary Htest Hk Hl) "Hclient Htest Hpromote Hview Hn Hcounts Hw Hrow Hroots".
    iDestruct (list_number_range with "Hn") as %[_ Hbound].
    have Hsize : 0 <= n <= limit by split; [lia|exact Hbound].
    iAssert ⌜consistent (storage w) ∧
        payloads (storage w) !! x = Some (hd,Published ListPayload items)⌝%I as %[Hvalid Hrow].
    { iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "[Hs _]".
      iDestruct (payload_lookup with "Hs Hrow") as %Hrow.
      iDestruct "Hs" as "[%Hvalid _]". done. }
    have Hslot : effective_slot (truth_world tests w) x = Some StoredLength.
    { have Hobj := Hvalid _ _ _ Hrow. rewrite /effective_slot.
      change (objects (truth_world tests w) !! x =
        Some (Some (sequence_record hd (Published ListPayload items)))) in Hobj.
      by rewrite Hobj. }
    have Htrace : selected_run model ask [y;x] (short_circuit how tt) w 3 (Returned z) w.
    { apply short_circuit_exact. exists (Returned b). split; last done.
      by apply (inherited_count limit fault tests x w hd ListPayload items Hslot Hrow Hbound). }
    have Hptr : selected_identity how p q b = ptr z by destruct how, (negb _).
    iApply wp_fupd. iApply (wp_operands (Id := Id) with "Hclient").
    iPoseProof (wp_stored_truth env p t tables mp sq Hordinary test helpers n Hsize
      with "Htest Hview Hn") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hview & Hn)".
    iExists (Returned b). iSplit; first done. rewrite /promote_branch.
    iPoseProof (wp_promote_operand promote p q k l _ Hk Hl (selected_member how p q b)
      with "Hpromote Hcounts") as "H".
    iApply (wp_wand with "H"). iIntros (u) "[-> Hcounts]".
    iMod (retain_selected γ objects _ how x y b w with "Hw Hroots") as "(Hw & Hroots & Hz)".
    iModIntro. rewrite /read_operand_post -Hptr. by iFrame.
  Qed.
End Read.
