From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup Methods TypeCall CallFrame MethodConstructor.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods ItemCalls Loan RootedOperation
  ClassLookup FilteredLookup LengthConversion CapturedMethod TypeCall CallFrame.

Section Lookup.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable attrs : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable borrow : O * O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable names : list Z -> O.

  Lemma implement_new_lookup prepare read :
    named_loan_spec runtime unicode borrow hold (λ _ x y, x = y) (names new_name) prepare -∗
    strong_get_spec attrs Attribute runtime unicode borrow hold read -∗
    rooted_operation runtime hold (lookup_new_from attrs names) (loan_binding prepare read).
  Proof.
    iIntros "#Hprepare #Hread !>" (cls w) "Hcls Hw".
    iApply (run_wand prepare with "(Hprepare Hcls Hw)").
    iIntros ([y k]) "(%Hpair & Ha & Hclose & Hw)".
    simpl in Hpair. destruct Hpair as (<- & -> & Hname).
    iApply (run_effect_wand with "(Hread [//] Ha Hw)").
    iIntros (out after _) "[Ha $]". by iApply "Hclose".
  Qed.
End Lookup.

Section Wrappers.
  Context {Σ : gFunctors} `{Countable Id} {W A Slot E : Type}.
  Variable model : constructor_methods W Id A Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable frame : A -> iProp Σ.
  Local Notation result := (api_result Id E).
  Local Notation status := (api_result unit E).
  Local Notation release := (release_value model).
  Local Notation invoke := (invoke_frame model).
  Local Notation refs := (success_refs hold).
  Local Notation action := (item_call_spec runtime hold frame).
  Variable drop : binding Σ Id unit.

  Definition new_binding (read : binding Σ Id result)
      (call : binding Σ (method_target Id * A) result) : binding Σ (Id * A) result :=
    dependent_binding (λ p, chain_binding (reindex_binding read fst)
      (cleanup_binding (reindex_binding call (λ f, (Target f (Some p.1),p.2))) drop)).

  (* The callable is consumed after use. The same class loan passes as
     the explicit leading argument and is returned on both exits. *)
  Lemma implement_python_new read call :
    rooted_operation runtime hold (lookup_new model) read -∗
    item_call_spec runtime (callable_refs hold) frame hold invoke call -∗
    drop_value_spec runtime hold release drop -∗
    action hold (python_new model) (new_binding read call).
  Proof.
    iIntros "#Hread #Hcall #Hdrop !>" (cls a w) "Hcls Ha Hw".
    iApply (run_chain runtime (reindex_binding read fst)
      (cleanup_binding (reindex_binding call (λ f, (Target f (Some cls),a))) drop)
      (cls,a) (lookup_new model cls) (λ f, cleanup release f (invoke (Target f (Some cls)) a)) w
      (λ out _, frame a ∗ hold cls ∗ refs out)%I with "[Ha Hcls Hw] []").
    - iApply (run_effect_frame runtime read cls (lookup_new model cls) w
        (λ out _, hold cls ∗ refs out)%I with "Ha (Hread Hcls Hw)").
    - iIntros (e mid _) "(Ha & Hcls & _)". by iFrame.
    - iIntros (f mid _) "(Ha & Hcls & Hf) Hw".
      iApply (release_captured runtime hold release
        (reindex_binding call (λ f, (Target f (Some cls),a))) drop f
        (invoke (Target f (Some cls)) a) mid (λ out, hold cls ∗ frame a ∗ refs out)%I
        with "Hdrop").
      iPoseProof ("Hcall" $! (Target f (Some cls)) a mid with "[Hf Hcls] Ha Hw") as "H".
      { by iFrame. }
      iApply (run_effect_wand with "H"). iIntros (out after _) "([Hf Hcls] & Ha & Hr)". by iFrame.
  Qed.

  Variable is_none : binding Σ Id bool.
  Variable fail : binding Σ Id status.

  Definition none_test_spec : iProp Σ :=
    (□ ∀ v w, hold v -∗ runtime w None -∗ run is_none v (λ b,
      ⌜b = bool_decide (v = none_object model)⌝ ∗ hold v ∗ runtime w None))%I.

  Definition invalid_init_spec : iProp Σ :=
    (□ ∀ v w, ⌜v ≠ none_object model⌝ -∗ hold v -∗ runtime w None -∗
      run_effect runtime fail v (reject (invalid_init model v)) w (λ _ _, hold v))%I.

  Definition validate_binding : binding Σ Id status.
  Proof.
    refine {| run := λ v Φ, run is_none v (λ b,
      run (cleanup_binding (if b then pure_binding (λ _, tt) else fail) drop) v Φ) |}.
    iIntros (v Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (b) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma validate_initializer v w :
    none_test_spec -∗ invalid_init_spec -∗ drop_value_spec runtime hold release drop -∗
    hold v -∗ runtime w None -∗
    run_effect runtime validate_binding v (check_initializer model v) w (λ _ _, emp)%I.
  Proof.
    iIntros "#Hnone #Hfail #Hdrop Hv Hw". iApply (run_wand is_none with "(Hnone Hv Hw)").
    iIntros (b) "(-> & Hv & Hw)". rewrite /run_effect /check_initializer.
    destruct (bool_decide (v = none_object model)) eqn:Hvalue.
    - iApply (release_captured runtime hold release (pure_binding (λ _, tt)) drop v
        (succeed tt) w (λ _ : status, emp)%I with "Hdrop").
      iApply (run_succeed with "Hw"). by iFrame.
    - apply bool_decide_eq_false in Hvalue.
      iApply (release_captured runtime hold release fail drop v (reject (invalid_init model v))
        w (λ _, emp)%I with "Hdrop").
      iApply (run_effect_wand with "(Hfail [//] Hv Hw)"). by iIntros (out after _) "$".
  Qed.

  (* If the descriptor or method raises, there is no result reference
     to release. Otherwise validation consumes even a successful None. *)
  Lemma implement_python_init call :
    action hold (init_result model) call -∗
    none_test_spec -∗ invalid_init_spec -∗ drop_value_spec runtime hold release drop -∗
    action no_loan (python_init model) (chain_binding call validate_binding).
  Proof.
    iIntros "#Hcall #Hnone #Hfail #Hdrop !>" (obj a w) "Ho Ha Hw".
    iApply (run_chain runtime call validate_binding (obj,a) (init_result model obj a)
      (check_initializer model) w (λ out _, hold obj ∗ frame a ∗ refs out)%I
      with "(Hcall Ho Ha Hw) []").
    - by iIntros (e mid _) "($ & $ & _)".
    - iIntros (v mid _) "(Ho & Ha & Hv) Hw".
      iPoseProof (validate_initializer v mid with "Hnone Hfail Hdrop Hv Hw") as "H".
      iApply (run_effect_wand with "H").
      iIntros ([u|e] after _) "_"; by iFrame.
  Qed.

  Context {N I : Type}.
  Variable base : constructor_model W Id A N I E.
  Variable use_new : N -> bool.
  Variable use_init : I -> bool.
  Local Notation installed := (install_methods model base use_new use_init).

  Lemma python_creator_slot n make :
    use_new n = true -> action hold (python_new model) make -∗
    selected_item_spec runtime hold frame hold (creation_choice installed)
      (invoke_creator installed n) (Construct n) make.
  Proof. intros Hn. rewrite /install_methods /= Hn. apply selected_item. Qed.

  Lemma python_initializer_slot i call :
    use_init i = true -> action no_loan (python_init model) call -∗
    initializer_spec installed runtime hold frame i call.
  Proof. intros Hi. iIntros "H". iApply select_initializer. by rewrite /install_methods /= Hi. Qed.
End Wrappers.
