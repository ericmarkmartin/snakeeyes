From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Integral IntegerWidths
  IndexedInteger LongOrder.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.LongOrder.
From SnakeEyes.CAPI Require Import Unary Scalar Integral.

Definition conversion order :=
  match order with ReleaseFirst => AsLong | ReportFirst => AsLongLong end.

Section LongOrder.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* On LP64 these operations have the same value projection and the
     same sentinel, but a different logical action. *)
  Definition ordered_spec order api :=
    unary_spec runtime receiver (signed m order) (narrow_entry (conversion order) api).

  Definition ordered_post order p x w v :=
    (receiver p x ∗ scalar_post runtime i64 id (-1) (signed m order x w) v)%I.

  Lemma ordered_equiv order api :
    ordered_spec order api ⊣⊢
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
        WP call_ptr api p {{ ordered_post order p x w }})%I.
  Proof.
    symmetry. destruct order; exact (scalar_unary_equiv runtime i64 id (-1) receiver _ api).
  Qed.

  Theorem as_long_equiv api :
    ordered_spec ReleaseFirst api ⊣⊢
    narrow_spec (indexed_model m) runtime receiver AsLong api.
  Proof.
    rewrite narrow_spec_equiv.
    exact (LongOrder.as_long_spec m runtime receiver (narrow_entry AsLong api)).
  Qed.

  Theorem as_long_long_refines api :
    (forall x w, covers_failures m x w) ->
    ordered_spec ReportFirst api -∗
    narrow_spec (indexed_model m) runtime receiver AsLongLong api.
  Proof.
    intros Hcover. rewrite narrow_spec_equiv. exact (LongOrder.as_long_long_refines m runtime receiver (narrow_entry AsLongLong api) Hcover).
  Qed.

  (* Callers can also discharge the side condition just for this input. *)
  Lemma wp_as_long_long_narrow api p x w :
    covers_failures m x w ->
    ordered_spec ReportFirst api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ narrow_post (indexed_model m) runtime receiver AsLongLong p x w }}.
  Proof.
    intros Hcover.
    iIntros "Hapi Hp Hw".
    iPoseProof (LongOrder.run_as_long_long m runtime receiver (narrow_entry AsLongLong api)
      p x w Hcover with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hz after Hstep) "[Hp Hw]". iFrame "Hp". iExists out, after.
    destruct out; by iFrame.
  Qed.

  Lemma wp_signed_known order api p x w out after :
    effect_at (signed m order x) w out after ->
    ordered_spec order api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v,
      ⌜val_to_Z v i64 = Some (encode_result id (-1) out).1⌝ ∗
      receiver p x ∗ runtime after (pending out) }}.
  Proof.
    intros Hout. rewrite ordered_equiv.
    iIntros "#Hapi Hp Hw". iApply (wp_wand with "(Hapi Hp Hw)").
    iIntros (v) "[$ H]". iDestruct "H" as (r last Hr) "H".
    apply Hout in Hr as [-> ->]. by destruct out.
  Qed.
End LongOrder.
