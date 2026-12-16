From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects StatusPrefix HookBody HookNotice.
From SnakeEyes.Iris Require Import Contract Argument Loan LoanFrame ScalarLoan LengthConversion
  DecodedLoan Realization RealizeEffects StatusPrefix.

Section Show.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable import get : binding Σ O (api_result O E).
  Variable call : binding Σ O (api_result unit E).
  Variable drop : binding Σ O unit.

  (* The imported module is dropped before display. The independent
     getter result survives the drop even when both objects alias. *)
  Definition show_entry := decoded (decoded import get drop) call drop.

  Lemma implement_show lookup display :
    loan_operation runtime hold hold (import_name p) import -∗
    loan_operation runtime hold hold lookup get -∗
    loan_operation runtime hold scalar display call -∗
    drop_value_spec runtime hold (release p) drop -∗
    loan_operation runtime hold scalar (show p lookup display) show_entry.
  Proof.
    iIntros "Himport Hget Hcall #Hdrop".
    iApply (decoded_loan runtime hold hold scalar (decoded import get drop) call drop
      (λ key,chain (import_name p key) (λ lib,cleanup (release p) lib (lookup lib)))
      display (release p) with "[Himport Hget] Hcall Hdrop").
    by iApply (decoded_loan with "Himport Hget Hdrop").
  Qed.

  Lemma realize_show :
    realizable import -> realizable get -> realizable call -> realizable drop ->
    realizable show_entry.
  Proof. intros. apply realize_decoded; [by apply realize_decoded|done|done]. Qed.
End Show.

Section Borrowed.
  Context {Σ : gFunctors} {W A B E K : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable extra : K -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable output : B -> iProp Σ.
  Variable key : K.
  Variable check : K -> effect W unit E.
  Variable body : A -> effect W B E.
  Variable first : binding Σ K (api_result unit E).
  Variable next : binding Σ A (api_result B E).
  Local Notation reserved := (reserved (extra key) runtime).
  Local Notation report := (reindex_binding first (λ _ : unit,key)).

  Definition prefix_entry := entry report next.

  Theorem prefix_with_key :
    loan_operation runtime extra scalar check first -∗
    loan_operation runtime input output body next -∗
    loan_operation runtime (kept (extra key) input) output
      (before (check key) body) prefix_entry.
  Proof.
    iIntros "#Hfirst #Hnext". rewrite loan_frame.
    iApply (loan_prefix reserved input output (check key) body report next).
    - iIntros "!>" (a w) "_ [Hkey Hw]".
      iApply (run_wand first with "(Hfirst Hkey Hw)"). iIntros (out) "H".
      iDestruct "H" as (u Hstep) "[[Hkey Hr] Hw]". iExists u. by iFrame.
    - by iApply (reserve_loan with "Hnext").
  Qed.

  Lemma realize_with_key :
    realizable first -> realizable next -> realizable prefix_entry.
  Proof. intros. apply realize_prefix; [by apply realize_reindex|done]. Qed.
End Borrowed.
