From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Collections HintExample SequenceIterator
  ArrayResize ArrayDrainExample ArrayClient.
From SnakeEyes.CAPI Require Import Unary Reference Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof Iteration.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable base : collection_model world obj obj.
  Variable runtime : world -> option obj -> iProp Σ.
  Variable receiver owned : loc -> obj -> iProp Σ.
  Local Notation run f n kind :=
    (wp_iterate (protocol f n) (observer base) custom runtime receiver owned kind).
  Local Notation spec f n op :=
    (collect_spec (profile base f n) runtime receiver owned op).

  (* The zero estimate forces growth, including a change in the
     identity of the tuple under construction. *)
  Lemma wp_tuple_grows client api q :
    fntbl_entry client (impl_client_sequence_tuple api) -∗
    spec Available zero SequenceTuple api -∗ receiver q Source -∗ runtime (start sample) None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ optional_ref owned (Some Value) v ∗
      runtime packed_result None ∗
      ⌜Indexed.contents (arrays (profile base Available zero))
        TuplePayload packed_result Value = Some [Item;Item;Iterator]⌝ }}.
  Proof.
    iIntros "Hfn Hapi Hq Hw".
    iPoseProof (run Available zero TuplePayload client api q Source (start sample) _ _
      ltac:(by split) tuple_aliases ltac:(by intros y [= <-])
      with "Hfn Hapi Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ [$ $]]".
    iPureIntro. exact (proj1 (visible_arrays base)).
  Qed.

  Lemma wp_list_grows client api q :
    fntbl_entry client (impl_client_sequence_list api) -∗
    spec Available zero SequenceList api -∗ receiver q Source -∗ runtime (start sample) None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ optional_ref owned (Some Target) v ∗
      runtime listed_result None ∗
      ⌜Indexed.contents (arrays (profile base Available zero))
        ListPayload listed_result Target = Some [Item;Item;Iterator]⌝ }}.
  Proof.
    iIntros "Hfn Hapi Hq Hw".
    iPoseProof (run Available zero ListPayload client api q Source (start sample) _ _
      eq_refl list_aliases ltac:(by intros y [= <-])
      with "Hfn Hapi Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ [$ $]]".
    iPureIntro. exact (proj1 (proj2 (visible_arrays base))).
  Qed.

  Lemma wp_tuple_failed_growth client api q :
    fntbl_entry client (impl_client_sequence_tuple api) -∗
    spec (Retire Grow) ArrayDrainExample.one SequenceTuple api -∗
    receiver q Source -∗ runtime (start pair_input) None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime retired (Some Overflow) }}.
  Proof.
    exact (run (Retire Grow) ArrayDrainExample.one TuplePayload client api q Source
      (start pair_input) _ _ ltac:(by split) tuple_failure ltac:(intros y Hbad; discriminate)).
  Qed.

  Lemma wp_list_failed_trim client api q :
    fntbl_entry client (impl_client_sequence_list api) -∗
    spec (Refuse Trim) eight SequenceList api -∗
    receiver q Source -∗ runtime (start [Item]) None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime disposed (Some Overflow) }}.
  Proof.
    exact (run (Refuse Trim) eight ListPayload client api q Source (start [Item]) _ _
      eq_refl list_failure ltac:(intros y Hbad; discriminate)).
  Qed.
End Clients.
