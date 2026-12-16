From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Conversion Integral MethodIndex
  IndexedInteger IndexedResult IntegralMethods.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods Loan
  RootedOperation RootedTest LengthConversion MethodIndex IndexedResult
  Consumption Realization RealizeEffects RealizeMethodIndex.

Section Entries.
  Context {Σ : gFunctors} {O E : Type}.
  Local Notation result := (api_result O E).
  Local Notation value := (binding Σ O result).
  Variable read : binding Σ O integer_view.
  Variable probe test : binding Σ O bool.
  Variable copy : binding Σ (O * Z) result.
  Variable drop : binding Σ O unit.
  Variable invoke index fail_trunc : value.
  Variable fail_int : binding Σ O (api_result (O * Z) E).
  Variable warn : binding Σ O (api_result unit E).

  Definition int_entry :=
    index_entry (chain_binding invoke (validate_binding read fail_int warn drop))
      probe copy drop.

  (* The earlier __trunc__ warning concerns the delegation itself.
     A returned integer proceeds directly to normalization. *)
  Definition trunc_result_entry : value.
  Proof.
    refine {| run := λ x Φ, run read x (λ seen, match seen with
    | NotInteger => run (cleanup_binding (branch test index fail_trunc) drop) x Φ
    | ExactValue n | SubclassValue n => run (normalizer probe copy drop) (x,n) Φ
    end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([|n|n]) "H"; by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_int :
    realizable read -> realizable probe -> realizable copy -> realizable drop ->
    realizable invoke -> realizable fail_int -> realizable warn ->
    realizable int_entry.
  Proof.
    intros Hr Hp Hc Hd Hi Hf Hw. apply realize_index; try done.
    apply realize_chain; first done. by apply realize_validate_index.
  Qed.

  Lemma realize_trunc_result :
    realizable read -> realizable probe -> realizable test -> realizable copy ->
    realizable drop -> realizable index -> realizable fail_trunc ->
    realizable trunc_result_entry.
  Proof.
    intros Hr Hp Ht Hc Hd Hi Hf.
    have Hnormal : realizable (normalizer probe copy drop).
    { apply realize_branch.
      - by apply realize_reindex.
      - apply realize_pure.
      - apply realize_cleanup; first done. by apply realize_reindex. }
    iIntros (x Φ) "H". iMod (Hr x _ with "H") as ([|n|n]) "H".
    - by iApply (realize_cleanup _ _ (realize_branch _ _ _ Ht Hi Hf) Hd).
    - by iApply (Hnormal (x,n)).
    - by iApply (Hnormal (x,n)).
  Qed.
End Entries.

Section Implementation.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : integral_methods W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation m := (indices p).
  Local Notation ints := (base m).
  Local Notation protocol := (int_validation p).
  Local Notation borrowed := (rooted_operation runtime hold).
  Local Notation consumed := (consuming runtime hold hold).
  Local Notation release_spec := (drop_value_spec runtime hold (release m)).

  Lemma acquire_integer call validate :
    borrowed (invoke_int p) call -∗
    validate_index_spec runtime hold protocol validate -∗
    acquire_index_spec runtime hold (int_acquire p) (chain_binding call validate).
  Proof.
    exact (chain_consumer runtime hold hold (hold_index hold) call validate
      (invoke_int p) (validate_index protocol)).
  Qed.

  Theorem implement_int read probe copy drop invoke fail warn :
    integer_view_spec runtime hold protocol read -∗
    probe_spec m runtime hold probe -∗ copy_spec m runtime hold copy -∗
    release_spec drop -∗ borrowed (invoke_int p) invoke -∗
    invalid_index_spec runtime hold protocol fail -∗
    index_warning_spec runtime hold protocol warn -∗
    borrowed (int_method p) (int_entry read probe copy drop invoke fail warn).
  Proof.
    iIntros "#Hread #Hprobe #Hcopy #Hdrop #Hinvoke #Hfail #Hwarn".
    iApply (implement_index (int_engine p) runtime hold _ _ _ _ (int_payload p)
      with "[] Hprobe Hcopy Hdrop").
    iApply (acquire_integer with "Hinvoke []").
    by iApply (implement_validation with "Hread Hfail Hwarn Hdrop").
  Qed.

  Lemma consume_recovered test index fail drop :
    rooted_test runtime hold (λ w x, flags p w x HasIndex) test -∗
    borrowed (public_index m) index -∗
    borrowed (λ x, reject (reject_trunc p x)) fail -∗ release_spec drop -∗
    consumed (λ x, cleanup (release m) x (recover_integral p x))
      (cleanup_binding (branch test index fail) drop).
  Proof.
    iIntros "#Htest #Hindex #Hfail #Hdrop".
    iApply (consume_release runtime hold hold (recover_integral p) with "[] Hdrop").
    by iApply (choose_operation runtime hold hold (λ w x, flags p w x HasIndex)
      (public_index m) (λ x, reject (reject_trunc p x)) with "Htest Hindex Hfail").
  Qed.

  Theorem implement_trunc_result read probe test copy drop index fail :
    integer_view_spec runtime hold protocol read -∗
    probe_spec m runtime hold probe -∗
    rooted_test runtime hold (λ w x, flags p w x HasIndex) test -∗
    copy_spec m runtime hold copy -∗ release_spec drop -∗
    borrowed (public_index m) index -∗
    borrowed (λ x, reject (reject_trunc p x)) fail -∗
    consumed (truncated p) (trunc_result_entry read probe test copy drop index fail).
  Proof.
    iIntros "#Hread #Hprobe #Htest #Hcopy #Hdrop #Hindex #Hfail !>" (tmp w) "Htmp Hw".
    iApply (run_wand read with "(Hread Htmp Hw)"). iIntros (seen) "(%Hseen & Htmp & Hw)".
    destruct seen as [|n|n].
    - change (integer_payload ints w tmp = None) in Hseen.
      rewrite /truncated Hseen. iPoseProof (consume_recovered test index fail drop
        with "Htest Hindex Hfail Hdrop") as "#H". by iApply ("H" with "Htmp Hw").
    - destruct Hseen as [Hn _]. change (integer_payload ints w tmp = Some n) in Hn.
      rewrite /truncated Hn. by iApply (run_normalizer m runtime hold probe copy drop
        (tmp,n) w Hn with "Hprobe Hcopy Hdrop Htmp Hw").
    - destruct Hseen as [Hn _]. change (integer_payload ints w tmp = Some n) in Hn.
      rewrite /truncated Hn. by iApply (run_normalizer m runtime hold probe copy drop
        (tmp,n) w Hn with "Hprobe Hcopy Hdrop Htmp Hw").
  Qed.
End Implementation.
