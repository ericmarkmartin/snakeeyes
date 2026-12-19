From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Errors RequiredRead.
From SnakeEyes.Iris Require Import Contract GuardedUnary EncodedResult RequiredResult.
From SnakeEyes.CAPI Require Import Binding Forward Reference ObjectCall Exception
  Errors OptionalObject OnAbsent.

Section Required.
  Context `{!refinedcG Σ} {W O E Arg X : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Variable input : Arg -> X -> iProp Σ.
  Variable valid : W -> X -> Prop.
  Variable action : X -> effect W (option O) E.
  Variable missing : W -> E -> W -> Prop.
  Variable values : Arg -> list val.
  Local Notation call f := (λ arg,Call (Val f) (Val <$> values arg)).
  Local Notation evidence := (λ out : api_result (option O) E,
    optional_ref owned (encode_result id None out).1).

  Definition optional_entry api :=
    guarded_unary runtime input valid action
      (logical evidence (projected_binding (call api) id)).

  Definition checked_entry client :=
    guarded_unary runtime input valid (λ x,required (action x) missing)
      (object_binding owned (call client)).

  (* Keep the typed-call proof separate from the nullable result.
     Parameter widths may depend on facts carried in the input loan. *)
  Theorem wp_observed params local fn api probe report client :
    on_absent params local fn api probe report ->
    (∀ a x,input a x -∗ ⌜Forall2 well_typed (values a) params⌝ ∗ input a x) ->
    fntbl_entry client fn -∗ optional_entry api -∗
    Iris.OptionalObject.indicator_spec runtime pointer_test (indicator_entry probe) -∗
    report_spec (indicator_entry report) runtime pointer_value missing -∗
    test_objects owned -∗
    checked_entry client.
  Proof.
    iIntros (Hshape Htyped) "#Hfn #Hapi #Hflag #Hreport #Htest".
    iPoseProof (test_strong owned with "Htest") as "#Hstrong".
    iPoseProof (RequiredResult.guarded runtime input valid action pointer_value owned
      missing (projected_binding (call api) id) pointer_test pointer_test
      (indicator_entry probe) (indicator_entry report)
      with "Hapi Hstrong Hflag Hreport") as "#Hchecked".
    iIntros "!>" (a x w Hv) "Ha Hw".
    iDestruct (Htyped with "Ha") as "[%Hvs Ha]".
    iPoseProof ("Hchecked" $! a x w with "[//] Ha Hw") as "H".
    by iApply (wp_on_absent _ _ _ _ _ _ client _ _ Hshape Hvs with "Hfn H").
  Qed.

  Theorem wp_require params local fn api probe report client :
    on_absent params local fn api probe report ->
    (∀ a x,input a x -∗ ⌜Forall2 well_typed (values a) params⌝ ∗ input a x) ->
    fntbl_entry client fn -∗ optional_entry api -∗
    occurred_spec runtime exception_type probe -∗
    report_spec (indicator_entry report) runtime pointer_value missing -∗
    test_objects owned -∗ test_indicator runtime exception_type -∗
    checked_entry client.
  Proof.
    iIntros (Hshape Htyped) "Hfn Hapi Hprobe Hreport Htest Hind".
    iApply (wp_observed params local fn api probe report client Hshape Htyped
      with "Hfn Hapi [Hprobe Hind] Hreport Htest").
    by iApply (test_occurred with "Hprobe Hind").
  Qed.
End Required.

Lemma no_memory_equiv `{!refinedcG Σ} {W O E : Type}
    (m : error_model W O E) (runtime : W -> option E -> iProp Σ) api :
  builtin_spec m runtime NoMemory api ⊣⊢
    report_spec (indicator_entry api) runtime pointer_value (set_builtin m NoMemory).
Proof. done. Qed.
