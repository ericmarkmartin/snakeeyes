From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Evaluation ExtendedStages
  Errors RequiredRead CheckedEvaluation.
From SnakeEyes.Iris Require Import Contract GuardedUnary ExtendedBinding.
From SnakeEyes.CAPI Require Import Binding Forward ObjectCall Reference Exception
  Errors OptionalObject OnAbsent RequiredResult Evaluation ExtendedBinding.

Definition parameters_ex :=
  [("code", PtrOp); ("globals", PtrOp); ("locals", PtrOp);
   ("args", PtrOp); ("nargs", IntOp i32); ("kws", PtrOp); ("nkws", IntOp i32);
   ("defs", PtrOp); ("ndefs", IntOp i32); ("kwdefs", PtrOp); ("closure", PtrOp)].

Section Checked.
  Context `{!refinedcG Σ} {W A O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Local Notation input := (extended_input receiver).
  Local Notation caller := (receive input).

  Lemma typed a x :
    caller a x -∗ ⌜Forall2 well_typed (extended_values a) parameters_ex⌝ ∗ caller a x.
  Proof.
    iIntros "H". iDestruct "H" as "(%Hcounts & Harg)".
    iSplit; last by iFrame. destruct Hcounts as [Hargs [Hkws Hdefs]].
    iPureIntro. unfold parameters_ex,extended_values. check_arguments.
  Qed.

  Variable missing : W -> E -> W -> Prop.

  Definition compact_checked (p : profile W A O E) valid client :=
    guarded_unary runtime caller valid (staged missing p)
      (object_binding owned (call_extended client)).

  Definition checked_api (m : evaluator W A O E) client :=
    guarded_unary runtime caller (condition m (max_int i32))
      (λ x,CheckedEvaluation.checked m missing x.1 x.2)
      (object_binding owned (call_extended client)).

  Lemma projection m client :
    compact_checked (ExtendedStages.project m) (condition m (max_int i32)) client
      ⊣⊢ checked_api m client.
  Proof.
    iApply GuardedUnary.equiv. intros s [env params] _ out t. apply CheckedEvaluation.agrees.
  Qed.

  Theorem wp_dispatch p valid fn client api probe report :
    on_absent parameters_ex "result" fn api probe report ->
    fntbl_entry client fn -∗ compact_extended runtime receiver owned p valid api -∗
    occurred_spec runtime exception_type probe -∗
    Iris.RequiredResult.report_spec (indicator_entry report) runtime pointer_value missing -∗
    test_objects owned -∗ test_indicator runtime exception_type -∗
    compact_checked p valid client.
  Proof.
    intros Hbody. exact (wp_require runtime owned exception_type caller valid
      (ExtendedStages.evaluate p) missing extended_values parameters_ex "result"
      fn api probe report client Hbody typed).
  Qed.

  Lemma wp_selected p (valid : W -> request O -> Prop) client a env params w :
    valid w (env,params) ->
    compact_checked p valid client -∗ input a env params -∗ runtime w None -∗
    WP call_extended client a {{ v,input a env params ∗
      object_post runtime owned (staged missing p (env,params) w) v }}.
  Proof.
    iIntros (Hv) "#Hapi Ha Hw". rewrite object_resources_equiv.
    by iApply ("Hapi" $! a (env,params) w with "[//] Ha Hw").
  Qed.

  Lemma wp_call_checked m client a env params w :
    valid m w env params -> safe_counts (max_int i32) params ->
    checked_api m client -∗ input a env params -∗ runtime w None -∗
    WP call_extended client a {{ v,input a env params ∗
      object_post runtime owned (CheckedEvaluation.checked m missing env params w) v }}.
  Proof.
    iIntros (Hv Hcounts) "#Hapi Ha Hw". rewrite object_resources_equiv.
    by iApply ("Hapi" $! a (env,params) w with "[] Ha Hw").
  Qed.
End Checked.
