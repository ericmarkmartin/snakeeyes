From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed SequenceStorage GraphTuple
  HintExample GraphCollection GraphIndex GraphSlot GraphSigned SignedScript.
From SnakeEyes.Iris Require Import GraphListExample GraphSignedExample.
From SnakeEyes.CAPI Require Import Indexed Ternary Reference Status Sequence.
From SnakeEyes.Examples.Indexed Require Import Code Proof.

Section Exact.
  Context `{!refinedcG Σ, Countable Id}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Local Notation state := (queue_state Id).
  Local Notation maximum := (max_int ssize_t).
  Variable base : sequence_model state Id Id maximum.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver owned_ref : loc -> Id -> iProp Σ.
  Local Notation model := (GraphSigned.model cfg reserve maximum base).
  Local Notation answer xs i :=
    (tuple_answer (index_id reserve) (at_index xs (tuple_index xs i))).

  (* For exact lists and tuples the same signed normalization works
     without making any assumptions on subclass callbacks. *)
  Lemma wp_signed_read client api p i n x w k h xs :
    val_to_Z i ssize_t = Some n -> view cfg w x = Some (k,h,xs) ->
    Z.of_nat (length xs) <= maximum ->
    fntbl_entry client (impl_client_sequence_get api) -∗
    sequence_get_spec model runtime receiver owned_ref api -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗
      new_ref_result runtime owned_ref (answer xs n) w v }}.
  Proof.
    iIntros (Hi Hview Hsize) "Hfn Hapi Hp Hw".
    iPoseProof (wp_sequence_get_client runtime receiver owned_ref model client api p i n x w Hi
      with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hread) "H".
    destruct (proj1 (fetch_at cfg reserve maximum base w x k h xs n Hview Hsize out after)
      Hread) as [-> ->]. done.
  Qed.

  Lemma wp_tuple_set client api p i q n x w h xs y :
    val_to_Z i ssize_t = Some n -> view cfg w x = Some (TuplePayload,h,xs) ->
    fntbl_entry client (impl_client_sequence_set api) -∗
    sequence_set_spec model runtime receiver api -∗
    receiver p x -∗ receiver q y -∗ runtime w None -∗
    WP call_three client p i q {{ v, receiver q y ∗ receiver p x ∗
      ⌜val_to_Z v i32 = Some (-1)⌝ ∗ runtime w (Some (report cfg HintExample.TypeFault)) }}.
  Proof.
    iIntros (Hi Hview) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_sequence_set_client runtime receiver model client api p i n q x y w Hi
      with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hwrite) "H".
    destruct (proj1 (immutable cfg reserve maximum base w x h xs n (Some y) Hview out after)
      Hwrite) as [-> ->]. done.
  Qed.
End Exact.

Local Open Scope nat_scope.

Section Subclass.
  Context `{!refinedcG Σ}.
  Variable runtime : queue_state nat -> option nat -> iProp Σ.
  Variable receiver owned_ref : loc -> nat -> iProp Σ.
  Local Notation maximum := (max_int ssize_t).
  Local Notation seq := (SignedScript.model config bounds maximum).

  (* The four postconditions compose with the same input handles.
     The caller can retain the new root from the read across all writes. *)
  Lemma wp_flipped_read client api p i :
    val_to_Z i ssize_t = Some (-1)%Z ->
    fntbl_entry client (impl_client_sequence_get api) -∗
    sequence_get_spec seq runtime receiver owned_ref api -∗
    receiver p 8 -∗ runtime before None -∗
    WP call_index client p i {{ v, receiver p 8 ∗
      optional_ref owned_ref (Some 5) v ∗ runtime flipped None }}.
  Proof.
    iIntros (Hi) "Hfn Hapi Hp Hw".
    iPoseProof (wp_sequence_get_client runtime receiver owned_ref seq client api p i (-1)
      8 before Hi with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hread) "H".
    destruct (proj1 (flipped_read maximum ltac:(done) out after) Hread) as [-> ->]. done.
  Qed.

  Lemma wp_flipped_set client api p i q :
    val_to_Z i ssize_t = Some (-2)%Z ->
    fntbl_entry client (impl_client_sequence_set api) -∗
    sequence_set_spec seq runtime receiver api -∗
    receiver p 8 -∗ receiver q 4 -∗ runtime flipped None -∗
    WP call_three client p i q {{ v, receiver q 4 ∗ receiver p 8 ∗
      ⌜val_to_Z v i32 = Some 0%Z⌝ ∗ runtime replaced None }}.
  Proof.
    iIntros (Hi) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_sequence_set_client runtime receiver seq client api p i (-2) q 8 4 flipped
      Hi with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hwrite) "H".
    destruct (proj1 (signed_set maximum ltac:(done) out after) Hwrite) as [-> ->]. done.
  Qed.

  Lemma wp_flipped_delete client api p i :
    val_to_Z i ssize_t = Some (-3)%Z ->
    fntbl_entry client (impl_client_sequence_delete api) -∗
    sequence_delete_spec seq runtime receiver api -∗ receiver p 8 -∗ runtime replaced None -∗
    WP call_index client p i {{ v, receiver p 8 ∗
      ⌜val_to_Z v i32 = Some 0%Z⌝ ∗ runtime shortened None }}.
  Proof.
    iIntros (Hi) "Hfn Hapi Hp Hw".
    iPoseProof (wp_sequence_delete_client runtime receiver seq client api p i (-3)
      8 replaced Hi with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hwrite) "H".
    destruct (proj1 (signed_delete maximum ltac:(done) out after) Hwrite) as [-> ->]. done.
  Qed.

  Lemma wp_still_negative client api p i q :
    val_to_Z i ssize_t = Some (-3)%Z ->
    fntbl_entry client (impl_client_sequence_set api) -∗
    sequence_set_spec seq runtime receiver api -∗
    receiver p 8 -∗ receiver q 4 -∗ runtime shortened None -∗
    WP call_three client p i q {{ v, receiver q 4 ∗ receiver p 8 ∗
      ⌜val_to_Z v i32 = Some (-1)%Z⌝ ∗ runtime rejected (Some 6) }}.
  Proof.
    iIntros (Hi) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_sequence_set_client runtime receiver seq client api p i (-3) q
      8 4 shortened Hi with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hwrite) "H".
    destruct (proj1 (rejected_set maximum ltac:(done) out after) Hwrite) as [-> ->]. done.
  Qed.
End Subclass.
