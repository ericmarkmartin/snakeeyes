From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls ReflectedComparison.
From SnakeEyes.Iris Require Import Contract Reference ObjectCall Comparison.
From SnakeEyes.CAPI Require Import Reference Status Binding ObjectCall Calls Comparison.
From SnakeEyes.Examples.Calls Require Import Code Proof.

Section Reflected.
  Context `{!refinedcG Σ}.
  Variable runtime : reverse_world -> option reverse_error -> iProp Σ.
  Variable receiver owned_ref : loc -> nat -> iProp Σ.

  (* The concrete C forwarder receives an owned result or the pending
     exception from the method body, even when lookup changed the base. *)
  Lemma wp_reflected mode client api p q i :
    comparison_tag i Less ->
    fntbl_entry client (impl_client_compare api) -∗
    comparison_spec runtime receiver owned_ref reverse_model Rich api -∗
    receiver p 2%nat -∗ receiver q 3%nat -∗ runtime (initial_reverse mode) None -∗
    WP Call (Val client) [Val p; Val q; Val i] {{ v,
      receiver p 2%nat ∗ receiver q 3%nat ∗
      owned_result runtime pointer_value owned_ref (object_answer mode) (object_world mode) v }}.
  Proof.
    iIntros (Htag) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_comparison reverse_model runtime receiver owned_ref Rich client api
      with "Hfn Hapi") as "Hclient".
    iEval (rewrite comparison_spec_equiv) in "Hclient".
    iPoseProof (run_known_comparison runtime receiver comparison_tag (compare_call reverse_model)
      (object_binding owned_ref (call_comparison client)) p q i 2%nat 3%nat Less
      (initial_reverse mode) (object_answer mode) (object_world mode) Htag
      (λ out after, proj1 (reverse_comparison mode out after))
      with "Hclient Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & -> & $ & $ & Hw)".
    rewrite -result_reference_equiv. by iFrame.
  Qed.

  (* The Boolean forwarder also consumes the comparison object after
     testing it. A method error skips both of those events. *)
  Lemma wp_reflected_bool mode client api p q i :
    comparison_tag i Less ->
    fntbl_entry client (impl_client_compare_bool api) -∗
    comparison_spec runtime receiver owned_ref reverse_model RichBool api -∗
    receiver p 2%nat -∗ receiver q 3%nat -∗ runtime (initial_reverse mode) None -∗
    WP Call (Val client) [Val p; Val q; Val i] {{ v,
      receiver p 2%nat ∗ receiver q 3%nat ∗
      int_result runtime bool_code (boolean_answer mode) (boolean_world mode) v }}.
  Proof.
    iIntros (Htag) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_comparison reverse_model runtime receiver owned_ref RichBool client api
      with "Hfn Hapi") as "Hclient".
    iEval (rewrite comparison_spec_equiv) in "Hclient".
    iPoseProof (run_known_comparison runtime receiver comparison_tag (compare_bool reverse_model)
      (int_binding bool_code (call_comparison client)) p q i 2%nat 3%nat Less
      (initial_reverse mode) (boolean_answer mode) (boolean_world mode) Htag
      (λ out after, proj1 (reverse_boolean mode out after))
      with "Hclient Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hval) "(-> & $ & $ & Hw)".
    rewrite int_result_equiv. by iFrame.
  Qed.
End Reflected.
