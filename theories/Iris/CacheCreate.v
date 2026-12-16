From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Mutation Names Modules ImportCache
  CacheInsertion ReturnOrDrop.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods LengthConversion
  Loan ResultLoan Consumption RootedTest ScalarLoan OperatorPhase ReturnOrDrop
  Realization RealizeEffects.

Section Create.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation ops := (module_ops m).
  Local Notation release := (release_value ops).
  Local Notation result := (api_result O E).
  Local Notation pair := (O * O)%type.
  Local Notation loan := (together hold hold).
  Local Notation refs := (success_refs hold).
  Variable fresh : binding Σ O result.
  Variable write : binding Σ (pair * O) (api_result unit E).
  Variable drop : binding Σ O unit.
  Local Notation drops := (drop_value_spec runtime hold release drop).

  Definition assign (p : pair) obj :=
    write_call (writes (names ops)) ItemWrite p.1 p.2 (Some obj).

  Definition fresh_spec := loan_operation runtime hold hold (new_named ops) fresh.
  Definition write_spec := loan_operation runtime (together loan hold) scalar
    (λ arg, assign arg.1 arg.2) write.

  Definition construct := result_entry (reindex_binding fresh (@snd O O))
    (return_binding write drop).

  (* The constructor borrows the name and has no access to the
     table loan. Both are available for the subsequent assignment. *)
  Lemma implement_create :
    fresh_spec -∗ write_spec -∗ drops -∗
    loan_operation runtime loan hold (λ p, create m p.1 p.2) construct.
  Proof.
    iIntros "#Hnew #Hwrite #Hdrop".
    iApply (implement_result runtime loan hold hold _ _
      (λ p, new_named ops p.2) (λ p, insert m p.1 p.2) with "[] []").
    - iIntros "!>" ([d name] w) "[Hd Hname] Hw".
      iApply (run_effect_wand with "(Hnew Hname Hw)").
      iIntros (out after _) "[Hname Hout]". by iFrame.
    - by iApply (implement_return runtime loan hold release assign write drop with "Hwrite Hdrop").
  Qed.

  Definition release_old := cleanup_binding (pure_binding (E := E) (λ _ : O, tt)) drop.
  Definition build (p : pair) := reindex_binding construct (λ _ : unit, p).
  Definition present (p : pair) := branch (inspect runtime (existing m)) (pure_binding id)
    (chain_binding release_old (build p)).
  Definition complete p := optional_binding (present p) (build p).

  Lemma discard_old : drops -∗ consuming runtime hold scalar (discard m) release_old.
  Proof.
    iIntros "#Hdrop".
    iApply (consume_release runtime hold scalar (λ _, succeed tt) _ release drop with "[] Hdrop").
    iIntros "!>" (x w) "Hx Hw". iExists w. by iFrame.
  Qed.

  (* The lookup root transfers directly on a module hit. Losing a
     nonmodule occurrence precedes allocation and may run callbacks. *)
  Theorem run_complete d name hit w :
    fresh_spec -∗ write_spec -∗ drops -∗
    hold d -∗ hold name -∗ accepted_ref hold hit -∗ runtime w None -∗
    run_effect runtime (complete (d,name)) hit (after_probe m d name hit) w
      (λ out _, loan (d,name) ∗ refs out).
  Proof.
    iIntros "#Hnew #Hwrite #Hdrop Hd Hname Hhit Hw".
    iPoseProof (implement_create with "Hnew Hwrite Hdrop") as "#Hcreate".
    destruct hit as [x|]; last by iApply ("Hcreate" $! (d,name) w with "[Hd Hname] Hw"); iFrame.
    iApply (run_branch runtime hold (existing m) _ _ _ x w _ with "[] Hhit Hw").
    { iApply inspect_ok. }
    iIntros "Hx Hw". rewrite /existing /after_probe. destruct (modules ops w x).
    - iExists w. by iFrame.
    - iPoseProof (discard_old with "Hdrop") as "#Hdiscard".
      iApply (run_chain runtime release_old (build (d,name)) x (discard m x)
        (λ _, create m d name) w _ _ with "(Hdiscard Hx Hw)").
      + iIntros (e after Hbad) "_". by destruct Hbad as (mid & [Heq _] & _).
      + iIntros ([] after _) "_ Hw".
        by iApply ("Hcreate" $! (d,name) after with "[Hd Hname] Hw"); iFrame.
  Qed.

  Lemma realize_construct :
    realizable fresh -> realizable write -> realizable drop -> realizable construct.
  Proof.
    intros Hnew Hwrite Hdrop. apply realize_result.
    - by apply realize_reindex.
    - by apply realize_return.
  Qed.

  Lemma realize_complete p :
    realizable fresh -> realizable write -> realizable drop -> realizable (complete p).
  Proof.
    intros Hnew Hwrite Hdrop.
    have Hbuild : realizable (build p) by apply realize_reindex, realize_construct.
    have Hold : realizable release_old by apply realize_cleanup; [apply realize_pure|done].
    have Hyes : realizable (present p).
    { apply realize_branch; [apply realize_inspect|apply realize_pure|by apply realize_chain]. }
    intros [x|] Φ; [exact (Hyes x Φ)|exact (Hbuild tt Φ)].
  Qed.
End Create.
