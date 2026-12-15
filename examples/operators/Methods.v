From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Operators OperatorOverride.
From SnakeEyes.Iris Require Import Contract Reference ObjectCall Operators.
From SnakeEyes.CAPI Require Import Binary Binding ObjectCall Operators OperatorBinding.
From SnakeEyes.Examples.Operators Require Import Code Proof Selected.

Section Replacement.
  Context `{!refinedcG Σ}.
  Variable receiver owned_ref : loc -> nat -> iProp Σ.
  Variable runtime : override_world -> option unit -> iProp Σ.

  (* __ne__ on the two reflected method objects replaced __radd__.
     The method which now runs returns the right operand as a new
     reference. Both input loans and the updated world are retained. *)
  Lemma wp_add_replacement client api p q :
    fntbl_entry client (operator_client (Binary Runtime.Operators.Add Ordinary) api) -∗
    binary_spec override_operators runtime receiver owned_ref (Binary Runtime.Operators.Add Ordinary) api -∗
    receiver p 3%nat -∗ receiver q 4%nat -∗ runtime initial_override None -∗
    WP call_pair client p q {{ v, receiver p 3%nat ∗ receiver q 4%nat ∗
      optional_owned pointer_value owned_ref (Some 4%nat) v ∗ runtime override_final None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_binary_binding override_operators runtime receiver owned_ref
      (Binary Runtime.Operators.Add Ordinary) client api with "Hfn Hapi") as "Hclient".
    iPoseProof (run_unary_known runtime (binary_loans receiver)
      (binary_action override_operators (Binary Runtime.Operators.Add Ordinary)) _ (p,q) (3%nat,4%nat)
      initial_override (Returned 4%nat) override_final
      (λ out after, proj1 (override_add out after))
      with "Hclient [$Hp $Hq] Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & -> & [$ $] & $)". done.
  Qed.
End Replacement.
