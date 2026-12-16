From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Modules ImportCache CacheInsertion.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods LengthConversion
  Loan ResultLoan RootedTest OperatorPhase CacheTable CacheCreate Realization RealizeEffects WithIterator.

Section Insert.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable inner : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation release := (release_value (module_ops m)).
  Local Notation result := (api_result O E).

  (* import_add_module borrows the installed mapping. There is no
     new table root or matching decref. The loan must span any
     callbacks in lookup, old-value release, construction and write.
     The closing wand restores the outer state on either exit. *)
  Definition table_loan (outer : W -> option E -> iProp Σ) (open : binding Σ unit O) :=
    (□ ∀ w, outer w None -∗ run open tt (λ d,
      ⌜d = table m w⌝ ∗ hold d ∗ inner w None ∗
      (∀ after err, hold d -∗ inner after err -∗ outer after err)))%I.

  Definition pinned (d : O) w err := (hold d ∗ inner w err)%I.
  Definition fixed d := reindex_binding (identity_binding (Σ := Σ) (A := O)) (λ _ : unit, d).

  Lemma lend_fixed d :
    (∀ w, table m w = d) -> ⊢ table_loan (pinned d) (fixed d).
  Proof.
    intros Hfixed. iIntros "!>" (w) "[Hd Hw]". iFrame. iSplit; first by rewrite Hfixed.
    by iIntros (after err) "$ $".
  Qed.

  Lemma realize_fixed d : realizable (fixed d).
  Proof. iIntros (u Φ) "H". by iExists d. Qed.

  Variable outer : W -> option E -> iProp Σ.
  Variable open : binding Σ unit O.
  Variable direct fallback : binding Σ (O * O) (api_result (option O) E).
  Variable fresh : binding Σ O result.
  Variable write : binding Σ (O * O * O) (api_result unit E).
  Variable drop : binding Σ O unit.
  Local Notation read := (select m inner direct fallback).
  Local Notation next := (complete m inner fresh write drop).

  Definition with_name := dependent_binding (λ p, chain_binding read (next p)).
  Definition insert_entry := dependent_binding (λ name : O,
    reindex_binding (loan_binding open (reindex_binding with_name (λ d, (d,name))))
      (λ _,tt)).

  Definition services := (table_loan outer open ∗
    dict_spec m inner hold direct ∗ mapping_spec m inner hold fallback ∗
    fresh_spec m inner hold fresh ∗ write_spec m inner hold write ∗
    drop_value_spec inner hold release drop)%I.

  Lemma run_name name w :
    services -∗ hold (table m w) -∗ hold name -∗ inner w None -∗
    run_effect inner with_name (table m w,name) (add_ref m name) w
      (λ out _, (hold (table m w) ∗ hold name) ∗ success_refs hold out).
  Proof.
    iIntros "#(_ & Hdict & Hmap & Hfresh & Hwrite & Hdrop) Hd Hname Hw".
    iPoseProof (run_select m inner hold direct fallback name w
      with "Hdict Hmap Hd Hname Hw") as "Hread".
    iApply (run_chain inner read (next (table m w,name)) (table m w,name)
      (probe m (table m w) name) (after_probe m (table m w) name) w _ _ with "Hread").
    - by iIntros (e after _) "[$ _]".
    - iIntros (hit mid _) "[[Hd Hname] Hhit] Hw".
      by iApply (run_complete m inner hold fresh write drop (table m w) name hit mid
        with "Hfresh Hwrite Hdrop Hd Hname Hhit Hw").
  Qed.

  Theorem implement_insert :
    services -∗ loan_operation outer hold hold (add_ref m) insert_entry.
  Proof.
    iIntros "#Hsvc !>" (name w) "Hname Hw".
    iPoseProof "Hsvc" as "#[Hopen _]".
    iApply (run_wand open with "(Hopen Hw)"). iIntros (d) "(-> & Hd & Hw & Hclose)".
    iPoseProof (run_name name w with "Hsvc Hd Hname Hw") as "H".
    iApply (run_wand with_name with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hrun) "[[[Hd Hname] Hout] Hw]".
    iExists after. iFrame. iSplit; first done. by iApply ("Hclose" with "Hd Hw").
  Qed.

  Lemma realize_insert :
    realizable open -> realizable direct -> realizable fallback ->
    realizable fresh -> realizable write -> realizable drop -> realizable insert_entry.
  Proof.
    intros Hopen Hdict Hmap Hfresh Hwrite Hdrop.
    have Hread : realizable read by apply realize_branch; [apply realize_inspect|done|done].
    have Hname : realizable with_name.
    { unfold with_name. apply WithIterator.realize_dependent. intros p.
      apply realize_chain; first done. by apply realize_complete. }
    intros name Φ. exact (realize_loan _ _ Hopen
      (realize_reindex _ (λ d,(d,name)) Hname) tt Φ).
  Qed.
End Insert.
