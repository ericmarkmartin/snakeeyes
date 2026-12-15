From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BuildPlan BuildUnits VariadicCalls StackCall StackPlan.
From SnakeEyes.CAPI Require Import Reference CString BuildInput BuildConverter BuildPlan BuildLink
  VariadicCalls StackCall.
From SnakeEyes.Examples.StackCall Require Import Code Proof.
Require SnakeEyes.CAPI.Vararg.
Local Open Scope list_scope.

Section Six.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : StackPlan.model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation actual := (input Σ W Id E).
  Local Notation rel := (operation m).

  Definition flat p x : plan actual :=
    let a := Object NCode p (Some x) in
    Arg a (Arg a (Arg a (Arg a (Arg a (Arg a EndPlan))))).
  Definition packed (grouped : bool) p x :=
    if grouped then Block TupleGroup (flat p x) EndPlan else flat p x.
  Definition bytes (grouped : bool) :=
    if grouped then [40;78;78;78;78;78;78;41] else [78;78;78;78;78;78].

  (* There are six roots even though every value is the same pointer. *)
  Definition roots p x := ([∗ list] y ∈ replicate 6 x, live_argument owned p (Some y))%I.

  Lemma unspent grouped h p x w out final :
    rel h None (packed grouped p x) false w out final <->
    grouped = false /\ exists e, out = Raised e /\ reserve (memory m) 6 w (Raised e) final.
  Proof.
    rewrite /operation unread. destruct grouped.
    - split; [intros [Hno _]; exfalso; apply Hno; repeat constructor|by intros [[=] _]].
    - split; [by intros [_ Hbad]|]. intros [_ Hbad]. split; last done.
      change (~ (6 ≤ 5)%nat). lia.
  Qed.

  Lemma untouched p x grouped :
    before runtime receiver owned (packed grouped p x) ⊣⊢ roots p x.
  Proof. by destruct grouped. Qed.

  Lemma all_consumed p x grouped :
    after receiver (packed grouped p x) ⊣⊢ emp.
  Proof. destruct grouped; rewrite /after /packed /flat /=; by rewrite !left_id. Qed.

  Definition values (p : loc) := replicate 6 (val_of_loc p).

  Theorem wp_occurrences client entry h target f p x grouped w :
    fntbl_entry client (impl_client_six entry) -∗
    function_api m runtime receiver owned six entry -∗
    live_argument receiver h (Some target) -∗ cstring_fraction f.1 f.2 (bytes grouped) -∗
    roots p x -∗ runtime w None -∗
    WP call function_args client (h,tt,f,values p) {{ v,
      live_argument receiver h (Some target) ∗ cstring_fraction f.1 f.2 (bytes grouped) ∗
      ((⌜grouped = false⌝ ∗ roots p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
           ∃ e final, ⌜reserve (memory m) 6 w (Raised e) final⌝ ∗ runtime final (Some e)) ∨
       object_post runtime owned (rel target None (packed grouped p x) true w) v) }}.
  Proof.
    iIntros "Hfn Hapi Ht Hf Hr Hw".
    iPoseProof (wp_six m runtime receiver owned with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_call m runtime receiver owned function_args unnamed six client h tt f
      (values p) target None (packed grouped p x) w with "Hclient Ht [] [Hf] [Hr] Hw") as "H".
    - by destruct grouped.
    - destruct grouped; do 6 (constructor; first done); constructor.
    - done.
    - iSplit; first by destruct grouped. destruct grouped; iExact "Hf".
    - by rewrite untouched.
    - iApply (wp_wand with "H"). iIntros (v) "($ & _ & [_ Hf] & H)".
      iAssert (cstring_fraction f.1 f.2 (bytes grouped)) with "[Hf]" as "$".
      { destruct grouped; iExact "Hf". }
      iDestruct "H" as (used) "[Hb H]". destruct used.
      + iEval (rewrite /back /StackReserve.resources /Iris.BuildCall.conditional all_consumed) in "Hb". by iRight.
      + iLeft. iDestruct "H" as (out final Hcall) "Hr".
        apply unspent in Hcall as [-> (e & -> & He)].
        iDestruct "Hr" as "[Hv Hw]". iSplit; first done.
        iEval (rewrite /back /StackReserve.resources /Iris.BuildCall.conditional untouched) in "Hb".
        by iFrame.
  Qed.
End Six.
