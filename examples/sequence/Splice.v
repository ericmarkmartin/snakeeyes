From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Slices SequenceStorage SequenceSplice
  GraphCollection GraphCollectionAPI GraphCollectionExample GraphList GraphListExchange GraphSplice SpliceExecution
  SpliceIterator.
From SnakeEyes.Iris Require Import ListFinalizerExample SpliceExample.
Require SnakeEyes.Iris.Slices.
From SnakeEyes.CAPI Require Import Indexed Slices Status Reference.
From SnakeEyes.Examples.Sequence Require Import Code Proof.

Local Open Scope nat_scope.
Local Notation state := (queue_state nat).
Local Notation table := (storage watch).
Local Notation selected := (edit appended 8 hdr [4;4]).

(* The list at index zero has already been replaced when the finalizer
   is called. The first drop is of seven, which has no callback. *)
Lemma reverse_cleanup after :
  release_stack table [5;7] selected after -> after = selected \/ after = repeated.
Proof.
  intros (mid & Hseven & last & Hfive & Hend).
  change (after = last) in Hend. subst last.
  destruct Hseven as [Hqueue [Hsame|[Hbad _]]]; last discriminate.
  have Heq : mid = selected by exact (queue_equal selected mid Hqueue Hsame). subst mid.
  destruct Hfive as [Hrest [Hsame'|[_ (h & y & ys & Hrow & Hgraph)]]].
  - left. exact (queue_equal selected after Hrest Hsame').
  - change (Some (hdr,Published ListPayload [4;4]) =
      Some (h,Published ListPayload (y :: ys))) in Hrow.
    injection Hrow as <- <- <-. right. exact (queue_equal repeated after Hrest Hgraph).
Qed.

Section Results.
  Variable base : slice_model state nat nat.
  Local Notation scripted b fail := (script watch b fail base).
  Local Notation m b fail := (GraphSplice.model watch b (scripted b fail)).
  Local Notation operation b fail :=
    (Iris.Slices.splice_result (m b fail) 8 0 2 (Some 4) before).

  Lemma script_known fail :
    prediction watch room (scripted room fail) before 8 (Some 4)
      (if fail then Raised 7 else Returned [4]) appended.
  Proof.
    have Hsafe : safe watch before.
    { have Hready : safe watch (GraphCollectionExample.start initial_items [8;9])
        by destruct (GraphCollectionExample.pair_ready initial_items); constructor.
      exact (safe_commit watch _ ListPayload 8 [9] Hready eq_refl). }
    have Hpredict := source_case watch room fail base before 8 hdr initial_items Hsafe eq_refl.
    by destruct fail.
  Qed.

  Lemma successful after :
    operation room false (Returned tt) after -> after = selected \/ after = repeated.
  Proof.
    intros (ys & mid & xs & installed & Hprep & Hrow & Hcommit & _ & Hdrop).
    destruct (script_known false _ _ Hprep) as [Heq Hseen].
    injection Heq as ->. subst mid.
    change (Some [5;7;4] = Some xs) in Hrow. injection Hrow as <-.
    apply (exact_commit watch appended 8 hdr [5;7;4] _ _ eq_refl) in Hcommit as [_ ->].
    exact (reverse_cleanup after Hdrop).
  Qed.

  Lemma unsuccessful fail e after :
    operation room fail (Raised e) after -> e = 7 /\ after = appended.
  Proof.
    intros Hstep. inversion Hstep as [err last Hprepare|
      ys mid err last Hprepare Hresize|]; subst.
    - destruct (script_known fail _ _ Hprepare) as [He ->]. destruct fail; last discriminate. by injection He as ->.
    - destruct (script_known fail _ _ Hprepare) as [He ->].
      destruct Hresize as [Hqueue [Hgraph Herr]]. split; first done.
      exact (queue_equal appended after Hqueue Hgraph).
  Qed.

  Lemma interrupted out after :
    operation room true out after -> out = Raised 7 /\ after = appended.
  Proof.
    destruct out as [[]|e].
    - intros (ys & mid & xs & installed & Hprep & _).
      by destruct (script_known true _ _ Hprep) as [[=] _].
    - intros Hfail. by destruct (unsuccessful true e after Hfail) as [-> ->].
  Qed.
End Results.

Section Client.
  Context `{!refinedcG Σ}.
  Variable runtime : state -> option nat -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.
  Variable base : slice_model state nat nat.
  Local Notation model fail :=
    (GraphSplice.model watch room (script watch room fail base)).

  (* The C proof sees the public relation. The counted graph has
     additional evidence for choosing a particular release outcome. *)
  Lemma wp_splice_callbacks client api p i j q :
    val_to_Z i ssize_t = Some 0%Z -> val_to_Z j ssize_t = Some 2%Z ->
    fntbl_entry client (impl_client_list_set_slice api) -∗
    slice_set_spec (model false) runtime receiver true api -∗
    receiver p 8 -∗ live_argument receiver q (Some 4) -∗ runtime before None -∗
    WP Call (Val client) (Val <$> slice_set_args p i j q)
      {{ v, (live_argument receiver q (Some 4) ∗ receiver p 8) ∗
        ((⌜val_to_Z v i32 = Some 0%Z⌝ ∗ (runtime selected None ∨ runtime repeated None)) ∨
         (⌜val_to_Z v i32 = Some (-1)%Z⌝ ∗ runtime appended (Some 7))) }}.
  Proof.
    iIntros (Hi Hj) "Hfn Hapi Hp Hq Hw".
    have Hlist : typed (model false) ListPayload before 8 by exists initial_items.
    iPoseProof (wp_splice_client (model false) runtime receiver client api p i j q 8 0 2
      (Some 4) before Hi Hj Hlist with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as ([[]|e] after Hstep) "H".
    - iLeft. iDestruct "H" as "[$ Hw]".
      destruct (successful base _ Hstep) as [-> | ->]; [by iLeft|by iRight].
    - iRight. by destruct (unsuccessful base false _ _ Hstep) as [-> ->].
  Qed.

  Lemma wp_splice_interrupted client api p i j q :
    val_to_Z i ssize_t = Some 0%Z -> val_to_Z j ssize_t = Some 2%Z ->
    fntbl_entry client (impl_client_list_set_slice api) -∗
    slice_set_spec (model true) runtime receiver true api -∗
    receiver p 8 -∗ live_argument receiver q (Some 4) -∗ runtime before None -∗
    WP Call (Val client) (Val <$> slice_set_args p i j q)
      {{ v, (live_argument receiver q (Some 4) ∗ receiver p 8) ∗
        ⌜val_to_Z v i32 = Some (-1)%Z⌝ ∗ runtime appended (Some 7) }}.
  Proof.
    iIntros (Hi Hj) "Hfn Hapi Hp Hq Hw".
    have Hlist : typed (model true) ListPayload before 8 by exists initial_items.
    iPoseProof (wp_splice_client (model true) runtime receiver client api p i j q 8 0 2
      (Some 4) before Hi Hj Hlist with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "H".
    by destruct (interrupted base out after Hstep) as [-> ->].
  Qed.
End Client.
