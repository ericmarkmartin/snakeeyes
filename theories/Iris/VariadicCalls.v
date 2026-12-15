From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Lookup Names Calls BuildValue
  VectorArguments VectorCall VariadicCalls.
From SnakeEyes.Iris Require Import Contract Effects ArgumentList BuildValue.

Section Specs.
  Context {Σ : gFunctors} {W Key Slot E H F S : Type} `{Countable Id}.
  Variable m : variadic_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : H -> Id -> iProp Σ.
  Local Notation result := (api_result Id E).

  (* An occurrence of the target can itself justify a repeated argument. *)
  Definition objects_spec kind arity (entry : binding Σ (list H) result) :=
    (□ ∀ (args loans : list (H * Id)) w,
      ⌜length args = arity ∧ covers loans args ∧ arguments_ok m kind w args.*2⌝ -∗
      borrowed_list receiver loans -∗ runtime w None -∗
      run_effect runtime entry args.*1 (by_objects m kind args.*2) w
        (λ _ _, borrowed_list receiver loans))%I.

  Lemma run_self entry h x w :
    objects_spec FunctionEntry 2 entry -∗ receiver h x -∗ runtime w None -∗
    run_effect runtime entry [h;h] (objects m x [x]) w (λ _ _, receiver h x).
  Proof.
    iIntros "#Hapi Hx Hw".
    iPoseProof ("Hapi" $! [(h,x);(h,x)] [(h,x)] w with "[] [Hx] Hw") as "Hcall".
    - iPureIntro. split; first done. split; first apply covers_twice. by repeat constructor.
    - by rewrite /borrowed_list /= right_id.
    - iApply (run_effect_wand with "Hcall"). iIntros (out after _) "H".
      by iEval (rewrite /borrowed_list /= right_id) in "H".
  Qed.

  Variable name : S -> option text -> iProp Σ.
  Variable format : F -> grouping -> list ownership -> iProp Σ.
  Local Notation call := (binding Σ (H * S * F * list H) result).

  Definition transfers (used : bool) args : iProp Σ :=
    if used then emp%I else borrowed_list owned (inputs Transfer args).

  Definition format_spec arity (entry : call) :=
    (□ ∀ h s f x key how (args : list (ownership * (H * Id))) loans w,
      ⌜length args = arity ∧ fits_stack false arity ∧
         covers loans ((h,x) :: inputs Retain args)⌝ -∗
      name s key -∗ format f how args.*1 -∗
      borrowed_list receiver loans -∗ borrowed_list owned (inputs Transfer args) -∗
      runtime w None -∗
      run entry (h,s,f,args.*2.*1) (λ out, ∃ used after,
        ⌜by_format m x key how (tagged_map snd args) used w out after⌝ ∗
        name s key ∗ format f how args.*1 ∗ borrowed_list receiver loans ∗
        transfers used args ∗ runtime after (pending out)))%I.

  (* Known method evidence can rule out both paths which leave N
     arguments untouched. No such evidence is needed for functions. *)
  Lemma run_named_transfer entry h s f p x key item w target mid :
    (forall r last, read_name (names m) Attribute x key w r last ->
                     r = Returned target /\ last = mid) ->
    dispatch (calls (vectors m)) mid target ≠ NotCallable ->
    format_spec 1 entry -∗ name s (Some key) -∗ format f Automatic [Transfer] -∗
    receiver h x -∗ owned p item -∗ runtime w None -∗
    run_effect runtime entry (h,s,f,[p])
      (cleanup (BuildValue.release (builder m)) target (formatted m target Automatic [(Transfer,item)]))
      mid (λ _ _, name s (Some key) ∗ format f Automatic [Transfer] ∗ receiver h x)%I.
  Proof.
    iIntros (Hread Hok) "#Hapi Hs Hf Hx Hitem Hw".
    iPoseProof ("Hapi" $! h s f x (Some key) Automatic [(Transfer,(p,item))] [(h,x)] w
      with "[] Hs Hf [Hx] [Hitem] Hw") as "Hrun".
    - iPureIntro. split; first done. split; [by repeat constructor|apply covers_self].
    - by rewrite /borrowed_list /= right_id.
    - by rewrite /borrowed_list /= right_id.
    - iApply (run_wand with "Hrun"). iIntros (out) "Hpost".
      iDestruct "Hpost" as (used after Hstep) "(Hs & Hf & Hx & _ & Hw)".
      destruct (known_method _ _ _ _ _ _ _ _ _ _ _ Hread Hok Hstep) as [_ Hstep'].
      iEval (rewrite /borrowed_list /= right_id) in "Hx". iExists after. by iFrame.
  Qed.

  Lemma run_missing_transfer entry h s f p x key item w :
    (forall found last, ~ read_name (names m) Attribute x key w (Returned found) last) ->
    format_spec 1 entry -∗ name s (Some key) -∗ format f Automatic [Transfer] -∗
    receiver h x -∗ owned p item -∗ runtime w None -∗
    run_effect runtime entry (h,s,f,[p]) (read_name (names m) Attribute x key) w
      (λ _ _, name s (Some key) ∗ format f Automatic [Transfer] ∗ receiver h x ∗ owned p item)%I.
  Proof.
    iIntros (Hmissing) "#Hapi Hs Hf Hx Hitem Hw".
    iPoseProof ("Hapi" $! h s f x (Some key) Automatic [(Transfer,(p,item))] [(h,x)] w
      with "[] Hs Hf [Hx] [Hitem] Hw") as "Hrun".
    - iPureIntro. split; first done. split; [by repeat constructor|apply covers_self].
    - by rewrite /borrowed_list /= right_id.
    - by rewrite /borrowed_list /= right_id.
    - iApply (run_wand with "Hrun"). iIntros (out) "Hpost".
      iDestruct "Hpost" as (used after Hstep) "(Hs & Hf & Hx & Hmove & Hw)".
      destruct Hstep as ([found|e] & mid & Hread & Hrest).
      { exfalso. exact (Hmissing found mid Hread). }
      destruct Hrest as [-> [-> ->]].
      iEval (rewrite /transfers /borrowed_list /= right_id) in "Hmove".
      iEval (rewrite /borrowed_list /= right_id) in "Hx".
      iExists mid. by iFrame.
  Qed.

  Lemma run_tuple entry h s f p x arg xs w :
    tuple_items m w arg = Some xs ->
    format_spec 1 entry -∗ name s None -∗ format f Automatic [Retain] -∗
    receiver h x -∗ receiver p arg -∗ runtime w None -∗
    run_effect runtime entry (h,s,f,[p])
      (cleanup (BuildValue.release (builder m)) arg (objects m x xs)) w
      (λ _ _, name s None ∗ format f Automatic [Retain] ∗ receiver h x ∗ receiver p arg)%I.
  Proof.
    iIntros (Htuple) "#Hapi Hs Hf Hx Harg Hw".
    iPoseProof ("Hapi" $! h s f x None Automatic [(Retain,(p,arg))] [(h,x);(p,arg)] w
      with "[] Hs Hf [Hx Harg] [] Hw") as "Hrun".
    - iPureIntro. split; first done. split; [by repeat constructor|apply covers_self].
    - rewrite /borrowed_list /= right_id. by iFrame.
    - by rewrite /borrowed_list /=.
    - iApply (run_wand with "Hrun"). iIntros (out) "Hpost".
      iDestruct "Hpost" as (used after [_ Hstep]) "(Hs & Hf & Hx & _ & Hw)".
      iEval (rewrite /borrowed_list /= right_id) in "Hx".
      iExists after. iFrame. iPureIntro. by apply (proj1 (automatic_tuple m x Retain arg xs w out after Htuple)).
  Qed.
End Specs.
