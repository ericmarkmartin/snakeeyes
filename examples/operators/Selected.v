From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Operators OperatorExamples.
From SnakeEyes.Iris Require Import Contract Reference ObjectCall Operators.
From SnakeEyes.CAPI Require Import Binary Ternary Binding ObjectCall Operators OperatorBinding.
From SnakeEyes.Examples.Operators Require Import Code Proof.

Section Forwarders.
  Context `{!refinedcG Σ}.
  Context {W O S E : Type}.
  Variable model : operator_model W O S E.
  Variable powers : power_model W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Lemma wp_binary_binding request client api :
    fntbl_entry client (operator_client request api) -∗
    binary_spec model runtime receiver owned_ref request api -∗
    generic_binary_spec runtime receiver model request
      (object_binding owned_ref (binary_arguments client)).
  Proof.
    rewrite -binary_spec_equiv. iIntros "#Hfn #Hapi !>" (p q x y w) "Hp Hq Hw".
    iApply (wp_operator_client with "Hfn Hapi Hp Hq Hw").
  Qed.

  Lemma wp_power_binding how client api :
    fntbl_entry client (match how with Ordinary => impl_client_power api
                                     | InPlace => impl_client_ipower api end) -∗
    power_spec powers runtime receiver owned_ref how api -∗
    generic_power_spec runtime receiver powers how
      (object_binding owned_ref (power_arguments client)).
  Proof.
    rewrite -power_spec_equiv. iIntros "#Hfn #Hapi !>" (p q r x y z w) "Hp Hq Hr Hw".
    iApply (wp_power_client with "Hfn Hapi Hp Hq Hr Hw").
  Qed.
End Forwarders.

Section Selected.
  Context `{!refinedcG Σ}.
  Variable receiver owned_ref : loc -> nat -> iProp Σ.
  Variable runtime : counter_world -> option counter_error -> iProp Σ.

  Lemma wp_counter_product how mode client api p q :
    fntbl_entry client (operator_client (Binary Multiply how) api) -∗
    binary_spec counter_operators runtime receiver owned_ref (Binary Multiply how) api -∗
    receiver p 0%nat -∗ receiver q 1%nat -∗ runtime (initial_counter mode) None -∗
    WP call_pair client p q {{ v, receiver p 0%nat ∗ receiver q 1%nat ∗
      owned_result runtime pointer_value owned_ref (product_out how mode)
        (product_world how mode) v }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_binary_binding counter_operators runtime receiver owned_ref
      (Binary Multiply how) client api with "Hfn Hapi") as "Hclient".
    iPoseProof (run_unary_known runtime (binary_loans receiver)
      (binary_action counter_operators (Binary Multiply how)) _ (p,q) (0%nat,1%nat)
      (initial_counter mode) (product_out how mode) (product_world how mode)
      (λ out after, proj1 (counter_product how mode out after))
      with "Hclient [$Hp $Hq] Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & -> & [$ $] & Hw)".
    rewrite -result_reference_equiv. by iFrame.
  Qed.

  Variable trace_runtime : list nat -> option unit -> iProp Σ.

  (* The accepted result aliases operand 0 and brings a separate
     ownership obligation. All three loans survive. *)
  Lemma wp_three_power_attempts how client api p q r :
    fntbl_entry client (match how with Ordinary => impl_client_power api
                                     | InPlace => impl_client_ipower api end) -∗
    power_spec trace_model trace_runtime receiver owned_ref how api -∗
    receiver p 0%nat -∗ receiver q 1%nat -∗ receiver r 2%nat -∗ trace_runtime [] None -∗
    WP call_three client p (val_of_loc q) r {{ v,
      receiver p 0%nat ∗ receiver q 1%nat ∗ receiver r 2%nat ∗
      optional_owned pointer_value owned_ref (Some 0%nat) v ∗ trace_runtime [2;1;2]%nat None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hr Hw".
    iPoseProof (wp_power_binding trace_model trace_runtime receiver owned_ref how client api
      with "Hfn Hapi") as "Hclient".
    iPoseProof (run_unary_known trace_runtime (power_loans receiver)
      (power_action trace_model how) _ (p,q,r)
      (0%nat,1%nat,2%nat) [] (Returned 0%nat) [2;1;2]%nat
      (λ out after, proj1 (three_power_attempts how out after))
      with "Hclient [$Hp $Hq $Hr] Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & -> & ($ & $ & $) & $)". done.
  Qed.
End Selected.
