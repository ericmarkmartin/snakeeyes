From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Integral IntegerWidths
  Conversion IndexedInteger NumberSize NumberSizeProjection.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods Keyed KeyedRefinement ExceptionFilter
  OperatorPhase Publication LengthConversion LongOrder Realization RealizeEffects RealizeFilter.
Require SnakeEyes.Iris.Conversion.

Section Bindings.
  Context {Σ : gFunctors} {O E : Type}.
  Local Notation number := (api_result Z E).
  Variable report : binding Σ Z number.
  Variable inspect : binding Σ E bool.
  Variable clear : binding Σ E unit.
  Variable replace : binding Σ (O * O) number.
  Variable drop : binding Σ O unit.
  Variable acquire : binding Σ O (api_result (O * Z) E).

  Definition read_binding := catch_binding (checked report) inspect clear.

  Definition recover_binding (item : O) (err : option O) (n : Z) : binding Σ (option Z) number.
  Proof.
    refine {| run := λ value Φ, match value, err with
      | Some v, _ => Φ (Returned v)
      | None, None => Φ (Returned (clip_index long_max n))
      | None, Some cls => run replace (cls,item) Φ
      end |}.
    iIntros ([v|] Φ Ψ) "H Hk"; first by iApply "Hk".
    destruct err; last by iApply "Hk". by iApply (run_wand with "H Hk").
  Defined.

  Definition convert_binding item err : binding Σ Z number :=
    dependent_binding (λ n, chain_binding read_binding (recover_binding item err n)).
  Definition finish_binding item err :=
    cleanup_binding (reindex_binding (convert_binding item err) (snd (A:=O)))
      (reindex_binding drop fst).
  Definition number_binding : binding Σ (O * option O) number :=
    dependent_binding (λ args, chain_binding (reindex_binding acquire fst)
      (finish_binding args.1 args.2)).

  Lemma realize_recover item err n :
    realizable replace -> realizable (recover_binding item err n).
  Proof.
    iIntros (Hr [v|] Φ) "H"; first by iExists (Returned v).
    destruct err as [cls|]; first by iApply (Hr (cls,item)).
    by iExists (Returned (clip_index long_max n)).
  Qed.

  Lemma realize_convert item err :
    realizable report -> realizable inspect -> realizable clear -> realizable replace ->
    realizable (convert_binding item err).
  Proof.
    intros Hreport Hi Hc Hr n Φ.
    apply (realize_chain read_binding (recover_binding item err n)); last by apply realize_recover.
    apply realize_catch; try done. by apply realize_checked.
  Qed.

  Lemma realize_number :
    realizable report -> realizable inspect -> realizable clear -> realizable replace ->
    realizable drop -> realizable acquire -> realizable number_binding.
  Proof.
    intros Hreport Hi Hc Hr Hd Ha [item err] Φ.
    apply (realize_chain (reindex_binding acquire fst) (finish_binding item err)).
    - by apply realize_reindex.
    - apply realize_cleanup; apply realize_reindex; last done. by apply realize_convert.
  Qed.
End Bindings.

Section Implementation.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable policy : overflow_policy W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation test := (is_overflow policy).
  Local Notation dismiss := (clear_overflow policy).
  Local Notation item_ref := (logical_handle hold).
  Local Notation class_ref := (logical_handle (accepted_ref hold)).

  Definition arguments item err := (hold item ∗ accepted_ref hold err)%I.

  (* The replacement may run an exception constructor. It receives
     both live references after clearing, with the updated world. *)
  Definition replace_spec (replace : binding Σ (O * O) (api_result Z E)) : iProp Σ :=
    (□ ∀ cls item w, hold cls -∗ hold item -∗ runtime w None -∗
      run_effect runtime replace (cls,item) (reject (replace_error policy cls item)) w
        (λ _ _, hold item ∗ hold cls))%I.

  Lemma run_read report inspect clear n w (P : iProp Σ) :
    report_spec m runtime report -∗
    exception_test_spec runtime test inspect -∗
    exception_clear_spec runtime test dismiss clear -∗
    P -∗ runtime w None -∗
    run_effect runtime (read_binding report inspect clear) n (read_index m policy n) w
      (λ _ _, P).
  Proof.
    iIntros "#Hreport #Hinspect #Hclear HP Hw".
    iPoseProof (run_checked m runtime report n w P with "Hreport HP Hw") as "Hread".
    iPoseProof (run_catch runtime test dismiss (λ _ : Z, emp%I) (checked report)
      inspect clear n w (read_size m n) P with "Hinspect Hclear [Hread]") as "H".
    { rewrite read_size_checked. iApply (run_effect_wand with "Hread").
      iIntros ([v|e] after _) "$"; done. }
    iApply (run_effect_wand with "H"). by iIntros (out after _) "[$ _]".
  Qed.

  Lemma run_recover replace item err n value w :
    replace_spec replace -∗ arguments item err -∗ runtime w None -∗
    run_effect runtime (recover_binding replace item err n) value
      (recover policy item err n value) w (λ _ _, arguments item err).
  Proof.
    iIntros "#Hreplace Hargs Hw". destruct value as [v|].
    - iExists w. by iFrame.
    - destruct err as [cls|]; last by iExists w; iFrame.
      iDestruct "Hargs" as "[Hx Hcls]". by iApply ("Hreplace" with "Hcls Hx Hw").
  Qed.

  Lemma run_convert report inspect clear replace item err n w :
    report_spec m runtime report -∗
    exception_test_spec runtime test inspect -∗
    exception_clear_spec runtime test dismiss clear -∗ replace_spec replace -∗
    arguments item err -∗ runtime w None -∗
    run_effect runtime (convert_binding report inspect clear replace item err) n
      (convert_index m policy item err n) w (λ _ _, arguments item err).
  Proof.
    iIntros "#Hreport #Hinspect #Hclear #Hreplace Hargs Hw".
    iPoseProof (run_read report inspect clear n w (arguments item err)
      with "Hreport Hinspect Hclear Hargs Hw") as "H".
    iApply (run_chain runtime (read_binding report inspect clear)
      (recover_binding replace item err n) n (read_index m policy n)
      (recover policy item err n) w with "H []").
    - by iIntros (e mid _) "$".
    - iIntros (value mid _) "Hargs Hw". by iApply (run_recover with "Hreplace Hargs Hw").
  Qed.

  Lemma run_finish report inspect clear replace drop item err tmp n w :
    report_spec m runtime report -∗
    exception_test_spec runtime test inspect -∗
    exception_clear_spec runtime test dismiss clear -∗ replace_spec replace -∗
    drop_value_spec runtime hold (release m) drop -∗
    arguments item err -∗ hold tmp -∗ runtime w None -∗
    run_effect runtime (finish_binding report inspect clear replace drop item err)
      (tmp,n) (finish m policy item err (tmp,n)) w (λ _ _, arguments item err).
  Proof.
    iIntros "#Hreport #Hinspect #Hclear #Hreplace #Hdrop Hargs Htmp Hw".
    iPoseProof (run_convert report inspect clear replace item err n w with
      "Hreport Hinspect Hclear Hreplace Hargs Hw") as "H".
    iApply (run_wand (convert_binding report inspect clear replace item err) with "H").
    iIntros (out) "H". iDestruct "H" as (mid Hvalue) "[Hargs Hw]".
    iApply (run_wand drop with "(Hdrop Htmp Hw)"). iIntros (_) "H".
    iDestruct "H" as (after Hd) "Hw". iExists after. iFrame. iPureIntro. by exists mid.
  Qed.

  Theorem implement_number (valid : W -> O -> option O -> Prop)
      report inspect clear replace drop acquire :
    report_spec m runtime report -∗
    exception_test_spec runtime test inspect -∗
    exception_clear_spec runtime test dismiss clear -∗ replace_spec replace -∗
    drop_value_spec runtime hold (release m) drop -∗
    acquire_index_spec runtime hold (index m) acquire -∗
    keyed_spec runtime item_ref class_ref valid (number_size m policy)
      (number_binding report inspect clear replace drop acquire).
  Proof.
    iIntros "#Hreport #Hinspect #Hclear #Hreplace #Hdrop #Hindex !>"
      (p q x err w _) "[-> Hx] [-> Herr] Hw".
    iApply (run_wand acquire with "(Hindex Hx Hw)").
    iIntros ([[tmp n]|e]) "H"; iDestruct "H" as (mid Hi) "([Hx Htmp] & Hw)".
    - iPoseProof (run_finish report inspect clear replace drop x err tmp n mid
        with "Hreport Hinspect Hclear Hreplace Hdrop [Hx Herr] Htmp Hw") as "H"; first by iFrame.
      iApply (run_wand (finish_binding report inspect clear replace drop x err) with "H").
      iIntros (out) "H". iDestruct "H" as (after Hfinish) "[[Hx Herr] Hw]".
      iExists after. iFrame. iPureIntro. split; last done. by exists (Returned (tmp,n)), mid.
    - iExists mid. iFrame. iPureIntro. split; last done. by exists (Raised e), mid.
  Qed.
End Implementation.

Section Contracts.
  Context {Σ : gFunctors} {W O E H P : Type}.
  Variable m : indexed_integer W O E.
  Variable policy : overflow_policy W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable error : P -> option O -> iProp Σ.
  Variable allowed : W -> O -> Prop.

  Definition valid w (_ : O) err := match err with None => True | Some cls => allowed w cls end.
  Definition size_spec := keyed_spec runtime receiver error valid (number_size m policy).

  Lemma run_number_known entry p q x err w out after :
    valid w x err -> effect_at (number_size m policy x err) w out after ->
    size_spec entry -∗ receiver p x -∗ error q err -∗ runtime w None -∗
    run entry (p,q) (λ r, ⌜r = out⌝ ∗ receiver p x ∗ error q err ∗
      runtime after (pending out))%I.
  Proof.
    intros Hvalid Hknown. apply (run_keyed_known runtime receiver error valid
      (number_size m policy) entry p q x err w out after Hvalid).
    intros r last. apply Hknown.
  Qed.
End Contracts.

Section Projection.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable m : indexed_integer W O E.
  Variable policy : overflow_policy W O E.
  Variable old : conversion_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable error : H -> option O -> iProp Σ.
  Local Notation accepted := (Iris.Conversion.valid old).

  Theorem size_refines entry :
    (forall x err w, accepted w x err ->
      shared_index m old x w /\ covers_large m policy old x err w) ->
    size_spec m policy runtime receiver error (exception_class old) entry -∗
    Iris.Conversion.index_size_spec old long_max runtime receiver error entry.
  Proof.
    intros Hrefine.
    apply (keyed_refines runtime receiver error accepted (number_size m policy)
      (index_size old long_max) entry).
    intros x err w Hvalid. destruct (Hrefine x err w Hvalid) as [Hindex Hcover].
    by apply projection_iff.
  Qed.
End Projection.
