From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  ReturnObject ReturnUpdate FrameTyping Framing FramedReturn ListPop RelativeIndex RelativePop.
From SnakeEyes.Palladium Require Import PopMeasurement.

Section Measured.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable x y : Id.
  Variable header target : sequence_header Id.
  Variable contents : list Id.
  Implicit Types (w : sequence_state Id) (rows : list Id) (methods : gmap Id length_slot).

  Definition current_list w z hd rows :=
    published_row hd ListPayload rows z w ∧
    object_at (objects w) z (sequence_record hd (Published ListPayload rows)).

  Definition measured_rows w rows :=
    current_list w x header rows ∧ (x ≠ y -> current_list w y target contents).

  (* Resolve the effective length of the object delivered to the
     caller. Its payload is the updated list only on an alias hit. *)
  Definition row_length methods hd rows : outcome Id :=
    match methods !! sequence_class hd with
    | Some StoredLength => length_result (checked_length limit fault (length rows))
    | Some (Override answer) => length_result (checked_length limit fault answer)
    | Some RaisingLength | None => Raised fault
    end.

  Definition delivered_length methods rows :=
    if decide (x = y) then row_length methods header rows
    else row_length methods target contents.

  Lemma inspect_row w z hd rows :
    current_list w z hd rows ->
    length_result (inspect_length limit fault w z) = row_length (slots w) hd rows.
  Proof.
    intros [Hrow Hrecord].
    have Hclass : class_id (sequence_record hd (Published ListPayload rows)) = sequence_class hd.
    { done. }
    rewrite /row_length /inspect_length /effective_slot Hrecord Hclass /slot_result.
    destruct (slots w !! sequence_class hd) as [[|answer|]|]; try done. by rewrite Hrow.
  Qed.

  Lemma inspect_delivered w rows :
    measured_rows w rows ->
    length_result (inspect_length limit fault w y) = delivered_length (slots w) rows.
  Proof.
    intros [Hx Hy]. rewrite /delivered_length. destruct (decide (x = y)) as [->|Hne].
    - by apply inspect_row.
    - by apply inspect_row; apply Hy.
  Qed.

  Variable fallible : bool.
  Variable items : list Id.
  Variable n : Z.
  Local Notation changed := (without_item items (pop_index (length items) n)).

  Definition observed_measure methods w out :=
    (out = delivered_length methods changed ∧ measured_rows w changed) ∨
    (fallible = true ∧ out = Raised fault ∧ measured_rows w items).

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation core := (graph_runtime objects γ id (sequence_extra fault γ η)).

  Lemma observe_both w err rows :
    core w err -∗ both_payloads γ η x y target contents header rows None w -∗
    ⌜measured_rows w rows⌝.
  Proof.
    rewrite state_store. iDestruct 1 as (rs) "[Hs _]".
    iIntros "[[Hx _] Hy]".
    iDestruct (payload_lookup with "Hs Hx") as %Hrow.
    iAssert ⌜consistent (storage w)⌝%I as %Hvalid.
    { by iDestruct "Hs" as "[$ _]". }
    iSplit; first by iPureIntro; split; [exact Hrow|apply Hvalid].
    iIntros (Hne). iEval (rewrite /other_payload decide_False //) in "Hy".
    iDestruct (payload_lookup with "Hs Hy") as %Htarget.
    iPureIntro. split; [exact Htarget|by apply Hvalid].
  Qed.

  Lemma observe_measure w out :
    core w (pending_error out) -∗
    pop_measure_post limit fault fallible γ η x y header target items contents n None w out -∗
    ⌜observed_measure (slots w) w out⌝.
  Proof.
    iIntros "Hw [[%Hout Hrows]|[%Hboth Hrows]]".
    - iDestruct (observe_both with "Hw Hrows") as %Hrows.
      iPureIntro. left. split; last done. rewrite Hout. by apply inspect_delivered.
    - destruct Hboth as [Hfail Hout]. iDestruct (observe_both with "Hw Hrows") as %Hrows.
      by iPureIntro; right.
  Qed.
End Measured.
