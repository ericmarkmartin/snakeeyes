From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Length Truth
  Indexed SequenceStorage GraphTuple GraphCollection GraphCollectionAPI GraphList GraphListEdit
  GraphSlot GraphSigned SignedScript GraphSize GraphTruth AppendLength AppendTruth.
From SnakeEyes.Iris Require Import Contract Effects Truth AppendLength.
From SnakeEyes.CAPI Require Import Unary Binary Binding Size Truth Status.
From SnakeEyes.Examples.Truth Require Import Code Proof.
From SnakeEyes.Examples.Length Require Code Proof AppendLength.

Local Notation maximum := (max_int ssize_t).
Local Notation wrapper op api :=
  (match op with IsTrue => impl_client_truth api | LogicalNot => impl_client_not api end).

Section Clients.
  Context `{Countable Id, !refinedcG Σ}.
  Variable cfg : collection_config Id.
  Local Notation state := (queue_state Id).
  Variable sq : sequence_model state Id Id maximum.
  Variable has_mapping : state -> Id -> bool.
  Variable mapping_count : Id -> effect state (length_value maximum) Id.
  Variable singleton : Id -> option bool.
  Variable has_bool : state -> Id -> bool.
  Variable test : Id -> effect state bool Id.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Local Notation slots := (GraphTruth.slots cfg maximum sq has_mapping singleton has_bool).
  Local Notation predicate := (GraphTruth.predicate test).
  Local Notation lengths := (GraphTruth.measure cfg maximum sq has_mapping mapping_count).
  Local Notation action :=
    (GraphTruth.truth cfg maximum sq has_mapping mapping_count singleton has_bool test).
  Local Notation spec := (truth_spec slots predicate lengths runtime receiver).

  Lemma wp_test op client api p x w out after :
    effect_at (action x) w out after ->
    fntbl_entry client (wrapper op api) -∗ spec op api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v i32 = Some (encode_result (truth_int op) (-1) out).1⌝ ∗
      receiver p x ∗ runtime after (pending out) }}.
  Proof.
    iIntros (Hdone) "Hfn Hapi Hp Hw".
    iPoseProof (wp_truth_client slots predicate lengths runtime receiver op client api p x w
      with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r last Hrun) "H".
    destruct (proj1 (Hdone _ _) Hrun) as [-> ->]. by destruct out.
  Qed.

  Lemma wp_array op client api p w x k h xs :
    GraphSlot.view cfg w x = Some (k,h,xs) -> Z.of_nat (length xs) <= maximum ->
    fntbl_entry client (wrapper op api) -∗ spec op api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v,
      ⌜val_to_Z v i32 = Some (truth_int op (negb (Nat.eqb (length xs) 0)))⌝ ∗
      receiver p x ∗ runtime w None }}.
  Proof.
    intros Hview Hfit.
    exact (wp_test op client api p x w _ w
      (GraphTruth.stored cfg maximum sq has_mapping mapping_count singleton has_bool test
        w x k h xs Hview Hfit)).
  Qed.
End Clients.

Section Subclass.
  Context `{Countable Id, !refinedcG Σ}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Variable reported : length_value maximum.
  Local Notation state := (queue_state Id).
  Local Notation result := (api_result bool Id).
  Variable enabled : state -> Id -> bool.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Local Notation sq := (AppendLength.callbacks cfg profile maximum reported).
  Local Notation mp := (AppendLength.mapping cfg maximum).
  Local Notation available := SignedScript.available.
  Local Notation slots := (AppendTruth.slots cfg profile maximum reported enabled).
  Local Notation method := (AppendTruth.predicate cfg profile).
  Local Notation predicate := (GraphTruth.predicate method).
  Local Notation lengths := (GraphTruth.measure cfg maximum sq available mp).
  Local Notation spec := (truth_spec slots predicate lengths runtime receiver).
  Local Notation self := (Length.AppendLength.self_spec cfg profile runtime receiver).
  Local Notation growth w x xs := (admit_size profile w x (S (length xs))).
  Local Notation grown w x h xs := (edit w x h (xs ++ [x])).

  Lemma wp_inherited op client api p x w h xs :
    subclass cfg w x h xs -> enabled w x = false -> Z.of_nat (length xs) <= maximum ->
    fntbl_entry client (wrapper op api) -∗ spec op api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v,
      ⌜val_to_Z v i32 = Some (truth_int op (negb (Nat.eqb (length xs) 0)))⌝ ∗
      receiver p x ∗ runtime w None }}.
  Proof.
    intros Hsub Hbool Hfit.
    exact (wp_test cfg sq available mp (λ _, None) (AppendTruth.has_bool enabled) method
      runtime receiver op client api p x w _ w
      (by_storage cfg profile maximum reported enabled w x h xs Hsub Hbool Hfit)).
  Qed.

  (* The real nb_bool body returns the status code from PyList_Append.
     Receiving zero on success therefore selects false, regardless of
     the stored length. A failure preserves the append exception. *)
  Lemma slot_contract slot append :
    fntbl_entry slot (Length.Code.impl_client_append_box_truth append) -∗
    self append -∗ list_call runtime receiver method (truth_binding IsTrue slot).
  Proof.
    iIntros "#Hfn #Happend !>" (p x w Hyes) "Hp Hw".
    iApply (Length.Proof.wp_client_append_box_truth with "Hfn").
    iPoseProof ("Happend" $! p x w with "[//] Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv last Hstep) "[Hp Hw]".
    destruct out as [[]|e].
    - iExists (Returned false). iSplit; first done. iExists last. iFrame.
      iPureIntro. by exists (Returned tt),last.
    - iExists (Raised e). iSplit; first done. iExists last. iFrame.
      iPureIntro. by exists (Raised e),last.
  Qed.

  Variable targets : source -> loc.
  Variable count : source -> loc.
  Local Notation handlers := (λ s, truth_binding IsTrue (targets s)).
  Local Notation sizes := (λ s, size_binding (count s)).
  Local Notation forwards op api :=
    (forwards_truth slots runtime receiver handlers sizes (truth_binding op api)).
  Local Notation installed append :=
    (fntbl_entry (targets Predicate) (Length.Code.impl_client_append_box_truth append)).

  (* Only the currently selected slot needs to be callable. In
     particular neither length slot is used to handle a raised error. *)
  Lemma run_predicate op api append p x w h xs :
    subclass cfg w x h xs -> enabled w x = true ->
    forwards op api -∗ installed append -∗ self append -∗
    receiver p x -∗ runtime w None -∗
    run (truth_binding op api) p (λ r,
      ⌜r = (if growth w x xs then Returned false else Raised (memory cfg))⌝ ∗ receiver p x ∗
      (if growth w x xs then runtime (grown w x h xs) None else runtime w (Some (memory cfg))))%I.
  Proof.
    iIntros (Hsub Henabled) "#Hforward Hfn Happend Hp Hw".
    have Hroute := AppendTruth.route cfg profile maximum reported enabled w x h xs Hsub.
    rewrite Henabled in Hroute.
    have Hvalid : available w x = true
      by rewrite /available (proj2 (target_exact _ _ _ _) (proj1 Hsub)).
    iPoseProof (slot_contract (targets Predicate) append with "Hfn Happend") as "#Hslot".
    iApply ("Hforward" $! p x w with "Hp Hw"). iIntros "Hp Hw".
    rewrite /truth_handler Hroute.
    iPoseProof ("Hslot" $! p x w with "[//] Hp Hw") as "H".
    iApply (run_wand (truth_binding IsTrue (targets Predicate)) with "H").
    iIntros (r) "H". iDestruct "H" as (last Hmethod) "[Hp Hw]".
    have Hcall : AppendTruth.action cfg profile maximum reported enabled x w r last.
    { eapply TruthBool; [exact Hroute|exact Hmethod]. }
    have Hstep := by_append cfg profile maximum reported enabled w x h xs Hsub Henabled.
    destruct (proj1 (Hstep _ _) Hcall) as [-> ->].
    by destruct (growth w x xs); iFrame.
  Qed.

  Lemma wp_override op client api append p x w h xs :
    subclass cfg w x h xs -> enabled w x = true ->
    fntbl_entry client (wrapper op api) -∗ forwards op api -∗ installed append -∗
    self append -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗
      if growth w x xs then ⌜val_to_Z v i32 = Some (truth_int op false)⌝ ∗
        runtime (grown w x h xs) None
      else ⌜val_to_Z v i32 = Some (-1)⌝ ∗ runtime w (Some (memory cfg)) }}.
  Proof.
    iIntros (Hsub Hbool) "Hfn Hforward Hslot Happend Hp Hw".
    iPoseProof (run_predicate op api append p x w h xs Hsub Hbool
      with "Hforward Hslot Happend Hp Hw") as "H".
    destruct op; iApply (wp_forward_ptr with "Hfn"); iApply (wp_wand with "H");
      iIntros (v) "H"; iDestruct "H" as (r) "(%Hv & -> & $ & Hw)";
      destruct (growth w x xs); by iFrame.
  Qed.
End Subclass.
