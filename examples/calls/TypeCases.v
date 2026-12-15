From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls TypeChecks MethodCheck CheckOverride.
From SnakeEyes.Iris Require Import Contract Keyed.
From SnakeEyes.CAPI Require Import Binary Status Binding Calls Keyed TypeChecks.
From SnakeEyes.Examples.Calls Require Import Code Proof.

Section Override.
  Context `{!refinedcG Σ}.
  Variable runtime : check_world -> option check_failure -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.

  (* The same generated C wrapper covers success, failed descriptor
     binding, refusal to enter, a callback error and a truth error. *)
  Lemma wp_checker_override mode client api p q :
    fntbl_entry client (impl_client_instance api) -∗
    test_spec (method_calls override_profile) runtime receiver InstanceTest api -∗
    receiver p 7%nat -∗ receiver q 8%nat -∗ runtime (begin_check mode) None -∗
    WP call_pair client p q {{ v, receiver p 7%nat ∗ receiver q 8%nat ∗
      int_result runtime bool_code (final_answer mode) (final_world mode) v }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_test _ _ _ InstanceTest with "Hfn Hapi") as "Hclient".
    iEval (rewrite test_spec_equiv) in "Hclient".
    iPoseProof (run_keyed runtime receiver receiver (λ _ _ _, True%type)
      (test_type (method_calls override_profile) InstanceTest) (int_binding bool_code (key_expr client))
      p q 7%nat 8%nat (begin_check mode)
      (λ out, ⌜out = final_answer mode⌝ ∗ receiver p 7%nat ∗ receiver q 8%nat ∗
        runtime (final_world mode) (pending_error out))%I I with "Hclient Hp Hq Hw []") as "H".
    { iIntros (out after Hstep) "Hp Hq Hw". apply override_test in Hstep as [-> ->]. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "(-> & $ & $ & Hw)". rewrite int_result_equiv. by iFrame.
  Qed.
End Override.
