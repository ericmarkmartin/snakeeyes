From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Indexed SequenceStorage
  GraphCollection GraphCollectionAPI GraphIndex GraphList GraphListExchange
  GraphSlot GraphSigned ListFinalizer.
From SnakeEyes.Iris Require Import ListFinalizerExample SignedReleaseExample.
From SnakeEyes.CAPI Require Import Indexed Reference Status Sequence.
From SnakeEyes.Examples.Indexed Require Import Code Proof.

Local Open Scope nat_scope.
Local Notation state := (queue_state nat).
Local Notation maximum := (max_int ssize_t).
Local Notation table := (storage watch).
Definition tail := edit appended 8 hdr [7;4].

Section Deletion.
  Variable base : sequence_model state nat nat maximum.
  Local Notation model := (GraphSigned.model watch reserve maximum base).

  (* The API exposes the timing of the callback only through the graph.
     A caller lacking the root count has to allow both return states. *)
  Lemma deletion out after :
    sequence_write model None 8 middle (-2) out after <->
      out = Returned tt /\ (after = shifted \/ after = appended).
  Proof.
    rewrite (write_at watch reserve maximum base middle 8 hdr items (-2) None out after
      eq_refl ltac:(done)).
    change (out = Returned tt /\ release_item table 5 shifted after <->
      out = Returned tt /\ (after = shifted \/ after = appended)).
    split.
    - intros [-> [Hqueue [Hgraph|[_ (h & x & xs & Hrow & Hgraph)]]]]; split; try done.
      + left. exact (queue_equal shifted after Hqueue Hgraph).
      + change (Some (hdr,Published ListPayload [4;7]) =
          Some (h,Published ListPayload (x :: xs))) in Hrow.
        injection Hrow as <- <- <-. right. exact (queue_equal appended after Hqueue Hgraph).
    - intros [-> [-> | ->]].
      + split; first done. split; first done. by left.
      + split; first done. split; first done. right. split; first done. by exists hdr,4,[7].
  Qed.

  Lemma retry_shifted :
    effect_at (λ w, sequence_write model None 8 w (-3)) shifted (Raised 6) shifted.
  Proof.
    intros out after. by rewrite (write_at watch reserve maximum base shifted 8 hdr
      [4;7] (-3) None out after eq_refl ltac:(done)).
  Qed.

  Lemma retry_appended :
    effect_at (λ w, sequence_write model None 8 w (-3)) appended (Returned tt) tail.
  Proof.
    intros out after. rewrite (write_at watch reserve maximum base appended 8 hdr [4;7;4]
      (-3) None out after eq_refl ltac:(done)).
    change (out = Returned tt /\ release_item table 4 tail after <->
      out = Returned tt /\ after = tail).
    split.
    - intros [-> [Hqueue [Hgraph|[Hbad _]]]]; last discriminate.
      split; first done. exact (queue_equal tail after Hqueue Hgraph).
    - intros [-> ->]. split; first done. split; first done. by left.
  Qed.

  Context `{!refinedcG Σ}.
  Variable runtime : state -> option nat -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.

  Lemma wp_delete_middle client api p i :
    val_to_Z i ssize_t = Some (-2)%Z ->
    fntbl_entry client (impl_client_sequence_delete api) -∗
    sequence_delete_spec model runtime receiver api -∗
    receiver p 8 -∗ runtime middle None -∗
    WP call_index client p i {{ v, receiver p 8 ∗ ⌜val_to_Z v i32 = Some 0%Z⌝ ∗
      (runtime shifted None ∨ runtime appended None) }}.
  Proof.
    iIntros (Hi) "Hfn Hapi Hp Hw".
    iPoseProof (wp_sequence_delete_client runtime receiver model client api p i (-2)
      8 middle Hi with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hwrite) "H".
    apply deletion in Hwrite as [-> Hafter]. iDestruct "H" as "[$ Hw]".
    destruct Hafter as [-> | ->]; [by iLeft|by iRight].
  Qed.

  (* Index -3 is valid exactly when the callback appended a third
     item. Both branches preserve the borrowed receiver. *)
  Lemma wp_retry client api p i :
    val_to_Z i ssize_t = Some (-3)%Z ->
    fntbl_entry client (impl_client_sequence_delete api) -∗
    sequence_delete_spec model runtime receiver api -∗
    receiver p 8 -∗ (runtime shifted None ∨ runtime appended None) -∗
    WP call_index client p i {{ v, receiver p 8 ∗
      ((⌜val_to_Z v i32 = Some (-1)%Z⌝ ∗ runtime shifted (Some 6)) ∨
       (⌜val_to_Z v i32 = Some 0%Z⌝ ∗ runtime tail None)) }}.
  Proof.
    iIntros (Hi) "Hfn Hapi Hp [Hw|Hw]".
    - iPoseProof (wp_sequence_delete_client runtime receiver model client api p i (-3)
        8 shifted Hi with "Hfn Hapi Hp Hw") as "H".
      iApply (wp_wand with "H"). iIntros (v) "[$ H]".
      iDestruct "H" as (out after Hwrite) "H".
      destruct (proj1 (retry_shifted out after) Hwrite) as [-> ->]. by iLeft.
    - iPoseProof (wp_sequence_delete_client runtime receiver model client api p i (-3)
        8 appended Hi with "Hfn Hapi Hp Hw") as "H".
      iApply (wp_wand with "H"). iIntros (v) "[$ H]".
      iDestruct "H" as (out after Hwrite) "H".
      destruct (proj1 (retry_appended out after) Hwrite) as [-> ->]. by iRight.
  Qed.
End Deletion.
