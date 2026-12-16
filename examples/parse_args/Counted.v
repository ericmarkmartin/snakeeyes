From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects BuilderProfile SequenceStorage
  ParseArgs ArgumentChoice.
From SnakeEyes.Iris Require Import Ownership Methods CountedGraph GraphArguments GroupState.
From SnakeEyes.CAPI Require Import Binary AsciiConversion ParseArgs HandleTable HandleDrop
  RootPointer PositionLink PositionCount.
From SnakeEyes.Examples.ParseArgs Require Import Proof.

Section Client.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Variable tab : table Id.
  Local Notation ptr := (address tab).
  Local Notation state := (counted γ ρ system typ).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 1%nat).
  Local Notation expected := (answer system typ).

  Theorem wp_guarded_load allow client api pin t f bytes h rs :
    matches (shape allow) bytes ->
    fntbl_entry client (selection_body allow pin api) -∗
    reader api -∗ pin_when γ tab pin (expected allow t h) -∗
    root γ t -∗ name f bytes -∗ state h rs None -∗
    WP call_pair client (ptr t) f.1
      {{ load_result γ ρ system typ tab h rs t f bytes (expected allow t h) }}.
  Proof.
    iIntros (Hm) "Hfn Hapi Hpin Ht Hf Hw".
    iApply (wp_selection allow with "Hfn"). iIntros (dest) "Hd".
    destruct allow.
    - by iApply (wp_guarded_calls γ ρ system typ tab true api pin h rs t f bytes dest
        (val_of_loc (ptr t)) Hm with "Hapi Hpin Ht Hf Hd Hw").
    - iDestruct (output_space with "Hd") as (old) "[Hd _]".
      by iApply (wp_guarded_calls γ ρ system typ tab false api pin h rs t f bytes dest
        old Hm with "Hapi Hpin Ht Hf Hd Hw").
  Qed.

  Theorem wp_load_counted allow client api pin t f bytes h rs :
    matches (shape allow) bytes ->
    fntbl_entry client (selection_body allow pin api) -∗
    reader api -∗ promotes γ tab pin -∗ root γ t -∗ name f bytes -∗ state h rs None -∗
    WP call_pair client (ptr t) f.1
      {{ load_result γ ρ system typ tab h rs t f bytes (expected allow t h) }}.
  Proof.
    iIntros (Hm) "Hfn Hapi Hpin Ht Hf Hw".
    iApply (wp_guarded_load allow client api pin t f bytes h rs Hm
      with "Hfn Hapi [Hpin] Ht Hf Hw"). by destruct (expected allow t h).
  Qed.

  Context `{!ghost_mapG Σ Id (sequence_entry Id)}.
  Variable policy : builder_profile Id.
  Variable η : gname.
  Variable empty none : Id.
  Local Notation counted_group := (precise policy γ η ρ empty none system typ).

  (* The same generated client works on a tuple from the builder.
     The sequence table and class cache stay suspended throughout. *)
  Theorem wp_guarded_group allow client api pin t f bytes w rs :
    matches (shape allow) bytes ->
    let out := expected allow t (sequence_heap w) in
    fntbl_entry client (selection_body allow pin api) -∗
    reader api -∗ pin_when γ tab pin out -∗ root γ t -∗ name f bytes -∗
    counted_group w rs None -∗
    WP call_pair client (ptr t) f.1 {{ v,
      root γ t ∗ name f bytes ∗ ⌜val_to_loc v = Some (outcome_pointer tab out)⌝ ∗
      success_refs (testable γ tab) out ∗
      counted_group w (with_return Some rs out) (pending out) }}.
  Proof.
    iIntros (Hm out) "Hfn Hapi Hpin Ht Hf [Hw Hr]".
    iPoseProof (wp_guarded_load allow client api pin t f bytes (sequence_heap w) rs Hm
      with "Hfn Hapi Hpin Ht Hf Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $ & Hw)". by iFrame.
  Qed.

  Theorem wp_load_group allow client api pin t f bytes w rs :
    matches (shape allow) bytes ->
    let out := expected allow t (sequence_heap w) in
    fntbl_entry client (selection_body allow pin api) -∗
    reader api -∗ promotes γ tab pin -∗ root γ t -∗ name f bytes -∗
    counted_group w rs None -∗
    WP call_pair client (ptr t) f.1 {{ v,
      root γ t ∗ name f bytes ∗ ⌜val_to_loc v = Some (outcome_pointer tab out)⌝ ∗
      success_refs (testable γ tab) out ∗
      counted_group w (with_return Some rs out) (pending out) }}.
  Proof.
    iIntros (Hm out) "Hfn Hapi Hpin Ht Hf Hw".
    iApply (wp_guarded_group allow client api pin t f bytes w rs Hm
      with "Hfn Hapi [Hpin] Ht Hf Hw"). by destruct (expected allow t (sequence_heap w)).
  Qed.
End Client.
