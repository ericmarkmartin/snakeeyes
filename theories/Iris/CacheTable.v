From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup Dictionary Names Modules ImportCache.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods OperatorPhase
  Loan LengthConversion Consumption ResultLoan RootedTest Realization RealizeEffects.

Section Table.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation ops := (module_ops m).
  Local Notation ns := (names ops).
  Local Notation release := (release_value ops).
  Local Notation result := (api_result (option O) E).

  Variable capture : binding Σ unit O.
  Variable direct fallback : binding Σ (O * O) result.
  Variable drop : binding Σ O unit.

  (* The interpreter retains its mapping independently of this extra
     strong occurrence. Capture and INCREF precede the reentrant lookup. *)
  Definition enter_spec (outer : W -> option E -> iProp Σ) :=
    (□ ∀ w, outer w None -∗ run capture tt (λ d,
      ⌜d = table m w⌝ ∗ hold d ∗ runtime w None))%I.

  Definition capture_spec := enter_spec runtime.

  Definition route_open (outer : W -> option E -> iProp Σ) exact (read : O -> O -> effect W (option O) E)
      (entry : binding Σ (O * O) result) :=
    (□ ∀ name w, ⌜exact_dict m w (table m w) = exact⌝ -∗
      hold (table m w) -∗ hold name -∗ runtime w None -∗
      run_effect outer entry (table m w,name) (read (table m w) name) w
        (λ out _, (hold (table m w) ∗ hold name) ∗ success_refs (accepted_ref hold) out))%I.

  Definition route_spec := route_open runtime.
  Definition dict_open outer := route_open outer true (lookup_value (dictionaries ns)) direct.
  Definition mapping_open outer := route_open outer false (optional_lookup (lookups ns) Item) fallback.
  Definition dict_spec := dict_open runtime.
  Definition mapping_spec := mapping_open runtime.

  Definition select := branch (inspect runtime (λ w (a : O * O), exact_dict m w a.1))
    direct fallback.

  Definition with_table := cleanup_binding select (reindex_binding drop fst).

  Definition read_table := dependent_binding (λ name : O,
    reindex_binding (loan_binding capture (reindex_binding with_table (λ d, (d,name))))
      (λ _,tt)).

  Lemma run_select_open outer name w :
    dict_open outer -∗ mapping_open outer -∗ hold (table m w) -∗ hold name -∗ runtime w None -∗
    run_effect outer select (table m w,name) (probe m (table m w) name) w
      (λ out _, (hold (table m w) ∗ hold name) ∗ success_refs (accepted_ref hold) out).
  Proof.
    iIntros "#Hdict #Hmap Hd Hname Hw".
    iApply (run_branch runtime (together hold hold) (λ u a, exact_dict m u a.1)
      _ direct fallback (table m w,name) w _ with "[] [Hd Hname] Hw").
    - iApply inspect_ok.
    - by iFrame.
    - iIntros "[Hd Hname] Hw". rewrite /probe /=.
      destruct (exact_dict m w (table m w)) eqn:Hex.
      + by iApply ("Hdict" $! name w with "[//] Hd Hname Hw").
      + by iApply ("Hmap" $! name w with "[//] Hd Hname Hw").
  Qed.

  Lemma run_select name w :
    dict_spec -∗ mapping_spec -∗ hold (table m w) -∗ hold name -∗ runtime w None -∗
    run_effect runtime select (table m w,name) (probe m (table m w) name) w
      (λ out _, (hold (table m w) ∗ hold name) ∗ success_refs (accepted_ref hold) out).
  Proof. apply run_select_open. Qed.

  (* The inner state can count the extra occurrence of the captured
     mapping. Keep the result across its release, even for a hit on
     the mapping itself. The lookup may install a different mapping. *)
  Theorem implement_find_open (outer : W -> option E -> iProp Σ) :
    enter_spec outer -∗ dict_open outer -∗ mapping_open outer -∗
    drop_value_spec outer hold release drop -∗
    loan_operation outer hold (accepted_ref hold) (find m) read_table.
  Proof.
    iIntros "#Hcapture #Hdict #Hmap #Hdrop".
    iIntros "!>" (name w) "Hname Hw".
    iApply (run_wand capture with "(Hcapture Hw)").
    iIntros (d) "(-> & Hd & Hw)".
    iPoseProof (run_select_open outer name w with "Hdict Hmap Hd Hname Hw") as "H".
    iApply (run_wand select with "H"). iIntros (out) "H".
    iDestruct "H" as (mid Hread) "[[[Hd Hname] Hout] Hw]".
    iApply (run_wand drop with "(Hdrop Hd Hw)"). iIntros (_) "H".
    iDestruct "H" as (after Hdrop) "Hw". iExists after. iFrame.
    iPureIntro. by exists mid.
  Qed.

  Theorem implement_find :
    capture_spec -∗ dict_spec -∗ mapping_spec -∗ drop_value_spec runtime hold release drop -∗
    loan_operation runtime hold (accepted_ref hold) (find m) read_table.
  Proof. apply implement_find_open. Qed.

  Lemma realize_table :
    realizable capture -> realizable direct -> realizable fallback -> realizable drop ->
    realizable read_table.
  Proof.
    intros Hkeep Hdict Hmap Hdrop.
    have Hread : realizable select by apply realize_branch; [apply realize_inspect|done|done].
    have Huse : realizable with_table by apply realize_cleanup; [done|by apply realize_reindex].
    intros name Φ. exact (realize_loan _ _ Hkeep
      (realize_reindex _ (λ d,(d,name)) Huse) tt Φ).
  Qed.
End Table.
