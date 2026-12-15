From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage GraphCollection
  GraphCollectionAPI GraphIndex GraphList GraphListExchange GraphListRelease ListFinalizer.
From SnakeEyes.Iris Require Import ListFinalizerExample.
From SnakeEyes.CAPI Require Import Indexed Ternary Stack Reference Status Array.
From SnakeEyes.Examples.Indexed Require Import Code Proof.

Local Open Scope nat_scope.

(* The public API knows which object is watched and what the callback
   can do, but it does not expose the external root count. *)
Lemma final_world after :
  list_replace (storage watch) 8 initial_items before 0 4 (Returned tt) after ->
  after = installed \/ after = again.
Proof.
  intros Hstep. inversion Hstep as [old mid last Hi Hcommit Hrelease|]; subst.
  apply (exact_commit watch before 8 hdr initial_items _ _ eq_refl) in Hcommit as [_ ->].
  change (Some 5 = Some old) in Hi. injection Hi as <-.
  destruct Hrelease as [Hqueue [Hsame | [_ (h & y & ys & Hrow & Hgraph)]]].
  - left. exact (queue_equal installed after Hqueue Hsame).
  - change (Some (hdr,Published ListPayload [4;7]) =
      Some (h,Published ListPayload (y :: ys))) in Hrow.
    injection Hrow as <- <- <-. right. exact (queue_equal again after Hqueue Hgraph).
Qed.

Lemma rejected_world e after :
  list_replace (storage watch) 8 initial_items before (-1)%Z 4 (Raised e) after ->
  e = 6 /\ after = before.
Proof.
  intros Hstep. inversion Hstep as [|mid err last Hi Hrelease Hfail]; subst.
  apply (failure_exact watch reserve) in Hfail as [-> ->].
  destruct Hrelease as [Hqueue [Hsame | [Hbad _]]]; last discriminate.
  split; first done. exact (queue_equal before mid Hqueue Hsame).
Qed.

Section Client.
  Context `{!refinedcG Σ}.
  Variable runtime : queue_state nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Local Notation table := (storage watch).

  Lemma wp_assignment client api inc p i q :
    val_to_Z i ssize_t = Some 0%Z ->
    fntbl_entry client (impl_client_list_set api inc) -∗
    incref_spec runtime receiver owned inc -∗ list_set_spec table runtime receiver owned api -∗
    receiver p 8 -∗ live_argument receiver q (Some 4) -∗ runtime before None -∗
    WP call_three client p i q {{ v, live_argument receiver q (Some 4) ∗ receiver p 8 ∗
      ⌜val_to_Z v i32 = Some 0%Z⌝ ∗ (runtime installed None ∨ runtime again None) }}.
  Proof.
    iIntros (Hi) "Hfn Hinc Hset Hp Hq Hw".
    iPoseProof (wp_list_set_client runtime receiver owned table client api inc p i 0 q
      8 4 before initial_items Hi eq_refl with "Hfn Hinc Hset Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as ([[]|e] after Hstep) "H".
    - iDestruct "H" as "[$ Hw]". destruct (final_world _ Hstep) as [-> | ->]; [by iLeft|by iRight].
    - inversion Hstep; discriminate.
  Qed.

  Lemma wp_invalid client api inc p i q :
    val_to_Z i ssize_t = Some (-1)%Z ->
    fntbl_entry client (impl_client_list_set api inc) -∗
    incref_spec runtime receiver owned inc -∗ list_set_spec table runtime receiver owned api -∗
    receiver p 8 -∗ live_argument receiver q (Some 4) -∗ runtime before None -∗
    WP call_three client p i q {{ v, live_argument receiver q (Some 4) ∗ receiver p 8 ∗
      ⌜val_to_Z v i32 = Some (-1)%Z⌝ ∗ runtime before (Some 6) }}.
  Proof.
    iIntros (Hi) "Hfn Hinc Hset Hp Hq Hw".
    iPoseProof (wp_list_set_client runtime receiver owned table client api inc p i (-1)%Z q
      8 4 before initial_items Hi eq_refl with "Hfn Hinc Hset Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as ([[]|e] after Hstep) "H".
    - inversion Hstep; discriminate.
    - by destruct (rejected_world e after Hstep) as [-> ->].
  Qed.
End Client.
