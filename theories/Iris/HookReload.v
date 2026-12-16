From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects HookReload.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods OperatorPhase Loan
  LoanFrame ScalarLoan ResultLoan LengthConversion DecodedLoan LookupOr Realization RealizeEffects.

Record entries (Σ : gFunctors) (O E : Type) := Entries {
  cached : binding Σ O (api_result (option O) E);
  load_library : binding Σ unit (api_result O E);
  reload_method : binding Σ (O * O) (api_result O E);
  release_ref : binding Σ O unit
}.
Arguments Entries {Σ O E} _ _ _ _.
Arguments cached {Σ O E} _.
Arguments load_library {Σ O E} _.
Arguments reload_method {Σ O E} _.
Arguments release_ref {Σ O E} _.

Section Reload.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable b : entries Σ O E.
  Local Notation key := (identifier p).
  Local Notation state := (reserved (hold key) runtime).
  Local Notation both := (together hold hold).
  Local Notation get := (cached b).
  Local Notation load := (load_library b).
  Local Notation apply_method := (reload_method b).
  Local Notation drop := (release_ref b).
  Local Notation dispose := (release p).
  Local Notation call := (HookReload.call p).

  Definition primitives :=
    (loan_operation runtime hold (accepted_ref hold) (read p) get ∗
     loan_operation runtime scalar hold (λ _,HookReload.load p) load ∗
     loan_operation runtime both hold call apply_method ∗
     drop_value_spec runtime hold dispose drop)%I.
  Definition realized :=
    realizable get ∧ realizable load ∧ realizable apply_method ∧ realizable drop.

  Definition library := reindex_binding (LookupOr.entry get load) (λ _ : O,key).
  Definition entry := result_entry library (release_entry apply_method drop).

  (* The fixed library identifier is borrowed from a long-lived root,
     separate from the caller and every temporary or result occurrence. *)
  Lemma implement_library :
    loan_operation runtime hold (accepted_ref hold) (read p) get -∗
    loan_operation runtime scalar hold (λ _,HookReload.load p) load -∗
    loan_operation state hold hold (λ _,acquire p) library.
  Proof.
    iIntros "Hget Hload".
    iPoseProof (implement_lookup_or runtime hold hold get load (read p) (HookReload.load p)
      with "Hget Hload") as "#Hlibrary".
    iIntros "!>" (obj w) "Hx [Hkey Hw]".
    iApply (run_wand (LookupOr.entry get load) with "(Hlibrary Hkey Hw)").
    iIntros (out) "H". iDestruct "H" as (t Hcall) "[[Hkey Hout] Hw]".
    iExists t. by iFrame.
  Qed.

  Theorem implement_reload :
    primitives -∗ loan_operation state hold hold (reload p) entry.
  Proof.
    iIntros "(Hget & Hload & Hcall & Hdrop)".
    iApply (implement_result state hold hold hold library (release_entry apply_method drop)
      (λ _,acquire p) (λ obj lib,cleanup dispose lib (call (obj,lib)))
      with "[Hget Hload] [Hcall Hdrop]").
    - by iApply (implement_library with "Hget Hload").
    - iApply (release_result state hold hold hold apply_method drop
        (λ obj lib,call (obj,lib)) dispose with "[Hcall] [Hdrop]").
      + iPoseProof (reserve_loan (hold key) runtime both hold call apply_method
          with "Hcall") as "#H". iIntros "!>" ([obj lib] w) "Ha Hw".
        by iApply ("H" $! (obj,lib) w with "Ha Hw").
      + by iApply (reserve_drop (hold key) runtime hold dispose drop with "Hdrop").
  Qed.

  Lemma realize_reload : realized -> realizable entry.
  Proof.
    intros (Hg & Hl & Hcall & Hd).
    apply realize_result; [apply realize_reindex; by apply realize_lookup_or|
      by apply realize_release].
  Qed.

  Variable first : binding Σ O (api_result O E).
  Definition import_reload := decoded first entry drop.

  Theorem implement_through make :
    primitives -∗ loan_operation runtime hold hold make first -∗
    loan_operation state hold hold (through p make) import_reload.
  Proof.
    iIntros "#Hops Hfirst".
    iPoseProof (implement_reload with "Hops") as "#Hreload".
    iDestruct "Hops" as "(_ & _ & _ & #Hdrop)".
    iApply (decoded_loan state hold hold hold first entry drop make (reload p) dispose
      with "[Hfirst] Hreload []").
    - by iApply (reserve_loan (hold key) runtime hold hold make first with "Hfirst").
    - by iApply (reserve_drop (hold key) runtime hold dispose drop with "Hdrop").
  Qed.

  Lemma realize_through : realized -> realizable first -> realizable import_reload.
  Proof.
    intros Hok Hfirst. apply realize_decoded; [done|by apply realize_reload|].
    exact (proj2 (proj2 (proj2 Hok))).
  Qed.
End Reload.
