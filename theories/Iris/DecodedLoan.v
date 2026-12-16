From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Loan Consumption LengthConversion
  Publication BorrowExport Realization RealizeEffects.

(* Decode a borrowed input into one temporary occurrence. Its owner
   must be released on both exits of the inner call, including when
   the inner result is another occurrence of the very same object. *)
Section Decoded.
  Context {Σ : gFunctors} {W A B C E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable hold : B -> iProp Σ.
  Variable result : C -> iProp Σ.
  Variable decode : binding Σ A (api_result B E).
  Variable call : binding Σ B (api_result C E).
  Variable drop : binding Σ B unit.

  Definition decoded := chain_binding decode (cleanup_binding call drop).

  Lemma decoded_loan first next release :
    loan_operation runtime input hold first decode -∗
    loan_operation runtime hold result next call -∗
    drop_value_spec runtime hold release drop -∗
    loan_operation runtime input result
      (λ a, chain (first a) (λ b, cleanup release b (next b))) decoded.
  Proof.
    iIntros "Hfirst Hnext Hdrop". iApply (chain_consumer with "Hfirst").
    by iApply (consume_release with "Hnext Hdrop").
  Qed.

  Lemma realize_decoded :
    realizable decode -> realizable call -> realizable drop -> realizable decoded.
  Proof.
    intros Hfirst Hnext Hdrop. apply realize_chain; first done. by apply realize_cleanup.
  Qed.

  Context {Handle Value : Type}.
  Variable resolve : binding Σ Handle A.
  Variable publish : binding Σ (api_result C E) Value.

  (* The same entry can be wrapped by owned_binding for a strong
     return or used as-is to return a borrowed handle. *)
  Definition through_decode := borrowed_entry resolve decoded publish.

  Lemma realize_through_decode :
    realizable resolve -> realizable decode -> realizable call ->
    realizable drop -> realizable publish -> realizable through_decode.
  Proof.
    intros Hresolve Hdecode Hcall Hdrop Hpublish.
    apply realize_borrowed; [done|by apply realize_decoded|done].
  Qed.
End Decoded.
