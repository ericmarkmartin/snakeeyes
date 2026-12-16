From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects VectorArguments VectorCall
  VariadicCalls ObjectArguments.
From SnakeEyes.Iris Require Import Contract Effects Realization BindingScope ArgumentList
  VectorCall VariadicCalls.

Section Adapter.
  Context {Σ : gFunctors} {Handle Frame R : Type}.
  Variable pack : list Handle -> Frame.
  Variable kind : vector_entry.
  Variable worker : binding Σ (Handle * Frame) R.

  (* The vector adapter consumes exactly the non-sentinel words. *)
  Definition pass : binding Σ (list Handle) R.
  Proof.
    refine {| run := λ hs Φ, match arrange kind hs with
    | Some (p,tail) => run worker (p,pack tail) Φ
    | None => False%I
    end |}.
    intros hs Φ Ψ. destruct (arrange kind hs) as [[p tail]|]; last by iIntros "[]".
    apply run_wand.
  Defined.

  Lemma realize_pass : realizable worker -> realizable pass.
  Proof.
    intros Hworker hs Φ. rewrite /pass /=.
    destruct (arrange kind hs) as [[p tail]|]; [apply Hworker|by iIntros "[]"].
  Qed.

  Lemma pass_ready hs p tail Φ :
    arrange kind hs = Some (p,tail) ->
    run pass hs Φ ⊣⊢ run worker (p,pack tail) Φ.
  Proof. intros H. by rewrite /pass /= H. Qed.
End Adapter.

Section Spec.
  Context {Σ : gFunctors} {W Key Slot E H Frame : Type} `{Countable Id}.
  Variable v : vector_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : H -> Id -> iProp Σ.
  Local Notation result := (api_result Id E).

  (* ObjArgs requires neither a format-string builder nor a model of
     C string interning. Its contract depends only on vector dispatch. *)
  Definition arguments_for (valid : W -> list Id -> Prop) (action : list Id -> effect W Id E)
      arity (entry : binding Σ (list H) result) : iProp Σ :=
    (□ ∀ (args loans : list (H * Id)) w,
      ⌜length args = arity ∧ covers loans args ∧ valid w args.*2⌝ -∗
      borrowed_list receive loans -∗ runtime w None -∗
      run_effect runtime entry args.*1 (action args.*2) w
        (λ _ _, borrowed_list receive loans))%I.

  Definition object_arguments kind :=
    arguments_for (allowed v kind) (invoke_objects v kind).

  Theorem objects_exact m kind arity entry :
    vectors m = v ->
    object_arguments kind arity entry ⊣⊢ objects_spec m runtime receive kind arity entry.
  Proof.
    intros Hv. rewrite /object_arguments /arguments_for /objects_spec -Hv.
    setoid_rewrite invoke_objects_exact. done.
  Qed.

  Variable kind : vector_entry.
  Variable pack : list H -> Frame.
  Variable target : H -> Id -> iProp Σ.
  Variable parameters : vector_entry -> Frame -> option Id -> vector_args Id -> iProp Σ.

  (* Even if the target is itself repeated, the caller need supply a
     single loan per distinct handle. Keep the closing wand until after
     dispatch and return that exact list on either exit. *)
  Definition prepare : iProp Σ :=
    (□ ∀ h f args loans w, ⌜covers loans ((h,f) :: args)⌝ -∗
      borrowed_list receive loans -∗ runtime w None ==∗
      ⌜Forall (live (heap_of v w)) args.*2⌝ ∗ target h f ∗
      parameters kind (pack args.*1) None (VectorArgs args.*2 []) ∗ runtime w None ∗
      (∀ after err, target h f -∗
        parameters kind (pack args.*1) None (VectorArgs args.*2 []) -∗
        runtime after err ==∗ borrowed_list receive loans ∗ runtime after err))%I.

  Definition positional_service (action : Id -> vector_args Id -> effect W Id E)
      (worker : binding Σ (H * Frame) result) : iProp Σ :=
    (□ ∀ h frame f xs w, ⌜ready v kind w f None (VectorArgs xs [])⌝ -∗
      target h f -∗ parameters kind frame None (VectorArgs xs []) -∗ runtime w None -∗
      run_effect runtime worker (h,frame) (action f (VectorArgs xs [])) w
        (λ _ _, target h f ∗ parameters kind frame None (VectorArgs xs [])))%I.

  Lemma expose_positional (valid : W -> list Id -> Prop) action arity worker :
    (∀ w xs, valid w xs -> eligible v kind w xs) ->
    prepare -∗ positional_service action worker -∗
    arguments_for valid (through kind action) arity (scoped (pass pack kind worker)).
  Proof.
    intros Hok. iIntros "#Hopen #Hvector !>" (args loans w [_ [Hcover Hvalid]]) "Hloans Hw".
    apply Hok in Hvalid. destruct (eligible_route v snd kind w args Hvalid) as ([h f] & tail & Hroute).
    have Hcover' : covers loans ((h,f) :: tail).
    { intros q Hq. apply Hcover. by rewrite -(arrange_members _ _ _ _ Hroute). }
    have Hnames := arrange_map snd _ _ _ _ Hroute.
    have Hhandles := arrange_map fst _ _ _ _ Hroute.
    iMod ("Hopen" $! h f tail loans w with "[//] Hloans Hw")
      as "(%Hlive & Hf & Hargs & Hw & Hclose)".
    have Hready := eligible_ready v _ _ _ _ _ Hvalid Hnames Hlive.
    iModIntro. rewrite (pass_ready _ _ _ _ _ _ _ Hhandles) /through Hnames.
    iPoseProof ("Hvector" $! h (pack tail.*1) f tail.*2 w
      with "[//] Hf Hargs Hw") as "H".
    iApply (run_wand worker with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[[Hf Hargs] Hw]".
    iMod ("Hclose" with "Hf Hargs Hw") as "[Hloans Hw]".
    iModIntro. iExists after. by iFrame.
  Qed.

  Theorem expose_vector arity worker :
    prepare -∗ vector_spec v runtime target parameters kind worker -∗
    object_arguments kind arity (scoped (pass pack kind worker)).
  Proof.
    iIntros "Hopen #Hvector".
    iApply (expose_positional _ _ _ _ (allowed_eligible v kind) with "Hopen").
    iIntros "!>" (h frame f xs w Hready) "Hf Ha Hw".
    by iApply ("Hvector" $! h frame f None (VectorArgs xs []) w with "[//] Hf Ha Hw").
  Qed.
End Spec.
