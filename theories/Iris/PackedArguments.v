From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Objects VectorArguments VectorCall PackedArguments.
From SnakeEyes.Iris Require Import Contract Argument Effects Calls Methods LengthConversion ReleaseAll
  Ownership RootList VectorArguments.

Section Expansion.
  Context {Σ : gFunctors} {W Key S E : Type} `{Countable Id}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable release : Id -> option E -> W -> W -> Prop.

  Definition expansion_ownership (arg : expanded_args Id) :=
    ([∗ list] x ∈ expanded_refs arg, hold x)%I.

  Definition loaded_arguments w arg :=
    (⌜expanded_ready m w arg⌝ ∗ expansion_ownership arg)%I.

  Variable build : binding Σ (Id * Id) (api_result (expanded_args Id) E).
  Variable invoke : binding Σ (Id * expanded_args Id) (api_result Id E).
  Variable drop : binding Σ Id unit.

  (* The original callable is saved across preparation. The callback
     sees the arguments and the world that preparation delivered. *)
  Definition invoke_expanded_spec :=
    (□ ∀ f arg w, ⌜expanded_ready m w arg⌝ -∗ hold f -∗ expansion_ownership arg -∗
      runtime w None -∗ run_effect runtime invoke (f,arg) (expanded_vector m f arg.2) w
        (λ out _, hold f ∗ expansion_ownership arg ∗ success_refs hold out))%I.

  Definition expanded_binding (f : Id) :=
    chain_binding build (cleanup_binding (reindex_binding invoke (λ arg, (f,arg)))
      (reindex_binding (drain_binding drop) expanded_refs)).

  Definition build_run prepare args kw w :=
    run_effect runtime build (args,kw) prepare w
      (λ out mid, hold args ∗ hold kw ∗ success_refs (loaded_arguments mid) out)%I.

  Lemma run_expanded prepare f args kw w :
    invoke_expanded_spec -∗ drop_value_spec runtime hold release drop -∗
    hold f -∗ build_run prepare args kw w -∗
    run_effect runtime (expanded_binding f) (args,kw)
      (expanded_call prepare (expanded_vector m f) release) w
      (λ out _, hold f ∗ hold args ∗ hold kw ∗ success_refs hold out)%I.
  Proof.
    iIntros "#Hcall #Hdrop Hf Hbuild".
    iPoseProof (run_effect_frame with "Hf Hbuild") as "Hbuild".
    iApply (run_chain with "Hbuild").
    - iIntros (e after _) "(Hf & Ha & Hk & _)". by iFrame.
    - iIntros (arg mid _) "(Hf & Ha & Hk & %Hready & Hrefs) Hw".
      iPoseProof ("Hcall" $! f arg mid with "[//] Hf Hrefs Hw") as "Happly".
      iApply (run_cleanup runtime (reindex_binding invoke (λ arg, (f,arg))) with "Happly").
      iIntros (out last _) "(Hf & Hrefs & Hout)".
      iIntros "Hw".
      iPoseProof (run_release_all runtime hold release drop (expanded_refs arg) (pending out) last
        with "Hdrop Hrefs Hw") as "Hdrain".
      iApply (run_wand (drain_binding drop) with "Hdrain").
      iIntros (u) "H". iDestruct "H" as (after Hrelease) "Hw". iExists after. by iFrame.
  Qed.

  (* Specialize only when expanding this source tuple and dictionary
     refines their observable packed call. The input handles and a new
     result reference survive all releases, including repeated aliases. *)
  Theorem run_expanded_packed prepare f args kw w :
    dispatch (calls m) w f = VectorCall ->
    expanded_refines m prepare release f args kw w ->
    invoke_expanded_spec -∗ drop_value_spec runtime hold release drop -∗
    hold f -∗ build_run prepare args kw w -∗
    run (expanded_binding f) (args,kw) (λ out,
      hold f ∗ hold args ∗ hold kw ∗ success_refs hold out ∗
      callback_post (calls m) runtime f (Some args) (Some kw) w out)%I.
  Proof.
    iIntros (Hroute Href) "Hcall Hdrop Hf Hbuild".
    iPoseProof (run_expanded with "Hcall Hdrop Hf Hbuild") as "Hrun".
    iApply (run_wand with "Hrun").
    iIntros (out) "Hpost". iDestruct "Hpost" as (after Hrun) "[(Hf & Ha & Hk & Hout) Hw]".
    iFrame "Hf Ha Hk Hout". iExists after. iFrame "Hw".
    iPureIntro. by eapply expanded_correct; eassumption.
  Qed.
End Expansion.

Section Graph.
  Context {W Key S E : Type} `{Countable Id, !objectsG Σ Id}.
  Variable m : vector_model W Id Key S E.
  Variable γ : object_names.
  Variable rest : W -> option E -> iProp Σ.
  Local Notation runtime := (vector_runtime γ (heap_of m) rest).
  Local Notation refs := (expansion_ownership (root γ)).

  (* The temporary array owns each value and the tuple itself. A
     reader may additionally require a root for each key. Materialize
     just those roots from the tuple edges for the duration of a call. *)
  Lemma borrow_expanded_keys w arg :
    expanded_ready m w arg ->
    runtime w None -∗ refs arg ==∗ runtime w None ∗
      argument_roots γ (Some arg.1) arg.2.
  Proof.
    iIntros ([_ Hvalid]) "Hw Hrefs". iDestruct "Hw" as (roots) "[Hs Hr]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    pose proof (valid_vector_members _ _ _ _ Hclosed Hvalid) as Hlive.
    rewrite expanded_members Forall_app in Hlive.
    iMod (acquire_list_roots _ _ _ _ (proj2 Hlive) with "Hs") as "[Hs Hkeys]".
    iModIntro. iSplitL "Hs Hr"; first by iExists _; iFrame.
    rewrite /argument_roots expanded_members list_roots_app. by iFrame.
  Qed.

  (* No revalidation of the old vector is needed after the call.
     Temporary key roots are released in the callback's final world. *)
  Lemma close_expanded_keys w err (arg : expanded_args Id) :
    runtime w err -∗ argument_roots γ (Some arg.1) arg.2 ==∗ runtime w err ∗ refs arg.
  Proof.
    rewrite /argument_roots expanded_members list_roots_app.
    iIntros "Hw [Hrefs Hkeys]". iDestruct "Hw" as (roots) "[Hs Hr]".
    iMod (release_list_roots with "Hs Hkeys") as "Hs". iModIntro.
    iSplitL "Hs Hr"; first by iExists _; iFrame. done.
  Qed.

  Local Notation result := (api_result Id E).
  Variable entry : binding Σ (Id * option Id * vector_args Id) result.

  Definition expanded_graph_binding : binding Σ (Id * expanded_args Id) result.
  Proof.
    refine {| run := λ p Φ,
      (|==> run entry (p.1,Some p.2.1,p.2.2) (λ out, |==> Φ out))%I |}.
    iIntros (p Φ Ψ) "H Hk". iMod "H" as "H". iModIntro.
    iApply (run_wand with "H"). iIntros (out) "H". iMod "H". iModIntro. by iApply "Hk".
  Defined.

  Lemma implement_expanded_callback :
    vector_call_spec γ (heap_of m) rest (name_key m) (expanded_vector m) (λ _, emp%I) entry -∗
    invoke_expanded_spec m runtime (root γ) expanded_graph_binding.
  Proof.
    iIntros "#Hentry !>" (f arg w Hready) "Hf Hargs Hw".
    rewrite /run_effect /=.
    iMod (borrow_expanded_keys _ _ Hready with "Hw Hargs") as "[Hw Hargs]". iModIntro.
    iPoseProof ("Hentry" $! f (Some arg.1) arg.2 w with "[] Hf Hargs [] Hw") as "Hcall";
      [by iPureIntro; apply Hready|done|].
    iApply (run_wand with "Hcall"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[(Hf & Hargs & _ & Hresult) Hw]".
    iMod (close_expanded_keys after _ arg with "Hw Hargs") as "[Hw Hrefs]".
    iModIntro. iExists after. by iFrame.
  Qed.
End Graph.
