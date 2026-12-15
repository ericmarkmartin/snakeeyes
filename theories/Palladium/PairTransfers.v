From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer AbstractCalls Identity IdentityFacts PairAnalysis PairFacts FrameFacts
  FrameAnalysis ObjectAnalysis Items ActionUpdate PairOperations ListEdits
  ListTransfer TransferCells TransferStorage Refinement.
From SnakeEyes.Iris Require Import SequenceProducts.

Section Transfers.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable receivers : duo Id.
  Variable headers : duo (sequence_header Id).
  Variable profile : pair_profile.
  Local Notation model := (paired_model limit fault receivers).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation core := (graph_runtime objects γ id aux).
  Local Notation result r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).
  Local Notation classes := (classes_match headers profile).
  Local Notation rec s := (pick receivers s).
  Local Notation hdr s := (pick headers s).
  Local Notation kind s := (pick (families profile) s).
  Implicit Types (ys : list Id) (rows : duo (list Id)) (info : duo facts) (r : report)
    (s : side) (w : sequence_state Id).

  Local Notation env := (pair_env γ η receivers headers profile).
  Local Notation operation := (transfer_action (pick receivers)).
  Local Notation changed ys rows info s op :=
    (env ys (transfer_rows op s rows) (transfer_effect op mode s info)).
  Implicit Types (op : transfer side).

  Lemma transfer_reads w rows s op :
    payloads (storage w) !! rec s = Some (hdr s,Published (kind s) (pick rows s)) ->
    payloads (storage w) !! rec (other s) =
      Some (hdr (other s),Published (kind (other s)) (pick rows (other s))) ->
    transfer_input (pick receivers) op w (source_items op rows).
  Proof.
    intros Hrow Hother. rewrite /transfer_input /source_items.
    destruct (transfer_source op) as [a|]; last done.
    exists (hdr a), (kind a). destruct (decide (a = s)) as [->|Hne]; first done.
    by have -> : a = other s by destruct a, s; done.
  Qed.

  Lemma source_live w op values :
    consistent (storage w) -> heap_closed (objects w) ->
    transfer_input (pick receivers) op w values -> items_live (storage w) values.
  Proof.
    intros Hconsistent Hclosed. rewrite /transfer_input.
    destruct (transfer_source op) as [a|]; last by intros -> y; rewrite elem_of_nil.
    intros (header & k & Hrow). apply full_slots_live.
    exact (stored_slots_live _ _ _ _ Hclosed (Hconsistent _ _ _ Hrow)).
  Qed.

  (* The source may be the destination itself. Both payload lookups
     refer to the pre-state and only one destination permission is
     consumed. The second receiver retains its payload. *)
  Lemma pair_transfer ys rows info s op (Q : postcondition Σ (sequence_state Id) Id) :
    kind s = ListPayload ->
    operation_typed γ δ objects aux (operation op) (env ys rows info) (rec s)
      (call_post (changed ys rows info s op) Q).
  Proof.
    intros Hfamily. apply typed_by_update. iIntros (w) "Hx Hw Henv".
    iEval (rewrite (pair_evidence _ _ _ _ _ _ _ _ _ s)) in "Henv".
    iDestruct "Henv" as "([Hpub %Hslot] & Hother & %Hneighbor)".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
    iDestruct (observe_sequence with "Hw Hother") as %[_ Hotherrow].
    have Hinput := transfer_reads _ rows s op Hrow Hotherrow.
    rewrite Hfamily in Hrow. iEval (rewrite Hfamily) in "Hpub". iSplit.
    { iPureIntro. exists (Returned tt), (edit_state w (rec s) (hdr s)
        (transfer_items op (pick rows s) (source_items op rows))).
      by apply (transfer_exact _ _ _ _ _ _ _ _ _ Hrow Hinput). }
    iIntros (out after Hact).
    apply (transfer_exact _ _ _ _ _ _ _ _ _ Hrow Hinput) in Hact as [-> ->].
    iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "(Hs & Hfault & _)".
    iDestruct (store_valid with "Hs") as %[_ Hheap].
    have Hlive := source_live _ _ _ Hvalid Hheap Hinput.
    iMod (transfer_store _ _ _ _ _ _ _ op _ Hlive with "Hs Hpub") as "[Hs Hpub]".
    iModIntro. iFrame "Hx". iSplitL "Hs Hfault".
    - rewrite state_store. iExists rs. by iFrame.
    - rewrite /call_post (pair_evidence _ _ _ _ _ _ _ _ _ s) /row_permission
        /sequence_type /transfer_rows /transfer_effect /change_one !pick_focus !pick_other Hfamily.
      by iFrame.
  Qed.

  Lemma catch_transfer ys rows info s op :
    kind s = ListPayload ->
    operation_typed γ δ objects aux (operation op) (env ys rows info) (rec s)
      (try_post (changed ys rows info s op) (λ e, env (e::ys) rows info) True (λ _, False)).
  Proof.
    intros Hkind.
    eapply operation_evidence; [exact (pair_transfer ys rows info s op (λ _ _, False%I) Hkind)|done|].
    intros w [[]|e]; [by iIntros "$"|by iIntros "[]"].
  Qed.
End Transfers.
