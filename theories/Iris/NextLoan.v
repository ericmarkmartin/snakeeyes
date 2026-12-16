From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan Argument LengthConversion
  ResultLoan Realization RealizeEffects.

(* Two independent input loans. Keep the first service's successful
   output while the second runs on its own argument, then retire it
   with the actual pending indicator. No premise relates the two
   input identities or requires their resources to be duplicable. *)
Section NextLoan.
  Context {Σ : gFunctors} {W E A B X Y : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable left : A -> iProp Σ.
  Variable right : B -> iProp Σ.
  Variable keep : X -> iProp Σ.
  Variable live : Y -> iProp Σ.
  Variable first : binding Σ A (api_result X E).
  Variable second : binding Σ B (api_result Y E).
  Variable drop : binding Σ X unit.
  Local Notation args := (A * B)%type.
  Local Notation borrow := (together left right).

  Definition begin_pair := reindex_binding first (@fst A B).
  Definition use_right := reindex_binding second (λ ax : args * X, ax.1.2).
  Definition next_entry := result_entry begin_pair (release_entry use_right drop).

  Theorem implement_next make call release :
    loan_operation runtime left keep make first -∗
    loan_operation runtime right live call second -∗
    drop_value_spec runtime keep release drop -∗
    loan_operation runtime borrow live
      (λ a, chain (make a.1) (λ x, cleanup release x (call a.2))) next_entry.
  Proof.
    iIntros "#Hfirst #Hsecond #Hdrop".
    iApply (implement_result runtime borrow keep live begin_pair (release_entry use_right drop)
      (λ a, make a.1) (λ a x, cleanup release x (call a.2))).
    - iIntros "!>" ([a b] w) "[Ha Hb] Hw".
      iApply (run_effect_wand with "(Hfirst Ha Hw)").
      iIntros (r after _) "[Ha Hx]". by iFrame.
    - iApply (release_result runtime borrow keep live use_right drop
        (λ a _, call a.2) release with "[] Hdrop").
      iIntros "!>" ([[a b] x] w) "[[Ha Hb] Hx] Hw".
      iApply (run_effect_wand with "(Hsecond Hb Hw)").
      iIntros (r after _) "[Hb Hy]". by iFrame.
  Qed.

  Lemma realize_next :
    realizable first -> realizable second -> realizable drop -> realizable next_entry.
  Proof.
    intros Hfirst Hsecond Hdrop. apply realize_result; first by apply realize_reindex.
    apply realize_release; last done. by apply realize_reindex.
  Qed.
End NextLoan.
