From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer AbstractCalls Identity IdentityFacts PairAnalysis PairFacts FrameFacts
  FrameAnalysis ObjectAnalysis Items ActionUpdate PairOperations
  Initialization Safety Named Lowering Correspondence InferAdequacy PairSound CallbackRefinement
  ResolveLabels ResolvedPair.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Tracing.
From SnakeEyes.Iris Require Import RootList Tracing Collection GraphBootstrap.

Section Bootstrap.
  Context `{Countable Id}.
  Variable h : object_heap Id.
  Variable receivers : duo Id.
  Variable headers : duo (sequence_header Id).
  Variable kinds : duo array_kind.
  Variable rows : duo (list Id).
  Local Notation x := receivers.1.
  Local Notation y := receivers.2.
  Local Notation px := (Published kinds.1 rows.1).
  Local Notation py := (Published kinds.2 rows.2).
  Local Notation cx := (sequence_class headers.1).
  Local Notation cy := (sequence_class headers.2).

  Definition profile_of := PairProfile kinds (bool_decide (cx = cy)).
  Definition pair_start :=
    SequenceState
      (SequenceWorld h {[x := (headers.1,px); y := (headers.2,py)]})
      {[cx := StoredLength; cy := StoredLength]}.
  Definition starting_pair := (starting_facts rows.1, starting_facts rows.2).

  Lemma pair_classes : classes_match headers profile_of.
  Proof. apply bool_decide_eq_true. Qed.

  Lemma pair_sizes : counts_match rows starting_pair.
  Proof. by intros []. Qed.

  Lemma pair_consistent :
    object_at h x (sequence_record headers.1 px) ->
    object_at h y (sequence_record headers.2 py) ->
    consistent (storage pair_start).
  Proof.
    intros Hx Hy z hdr p Hz. simpl in Hz.
    apply lookup_insert_Some in Hz as [[<- [= <- <-]]|[_ Hz]]; first done.
    apply lookup_singleton_Some in Hz. by destruct Hz as [<- [= <- <-]].
  Qed.

  Context (Σ : gFunctors) `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.

  Lemma bootstrap_pair fault :
    separate receivers -> heap_closed h ->
    object_at h x (sequence_record headers.1 px) ->
    object_at h y (sequence_record headers.2 py) ->
    live h fault ->
    ⊢ |==> ∃ γ η,
      list_roots γ [x;y] ∗ graph_runtime objects γ id (sequence_extra fault γ η) pair_start None ∗
      evidence (pair_env γ η receivers headers profile_of [] rows starting_pair) pair_start.
  Proof.
    intros Hsep Hclosed Hx Hy Hfault. rewrite /separate in Hsep.
    iMod (bootstrap_graph h ∅ Hclosed) as (γ) "([Hs Hfacts] & _ & _)".
    { intros z Hz. multiset_solver. }
    iMod (root_acquire γ h ∅ x (ex_intro _ _ Hx) with "Hs") as "[Hs Hx]".
    iMod (root_acquire γ h _ y (ex_intro _ _ Hy) with "Hs") as "[Hs Hy]".
    iMod (root_acquire γ h _ fault Hfault with "Hs") as "[Hs Hfault]".
    have Hlx : records h !! x = Some (sequence_record headers.1 px)
      by rewrite /records lookup_omap Hx.
    have Hly : delete x (records h) !! y = Some (sequence_record headers.2 py)
      by rewrite lookup_delete_ne // /records lookup_omap Hy.
    iEval (rewrite /group_facts (big_sepM_delete _ _ _ _ Hlx)) in "Hfacts".
    iDestruct "Hfacts" as "[Hdx Hfacts]".
    iDestruct (big_sepM_lookup _ _ _ _ Hly with "Hfacts") as "Hdy".
    iMod (ghost_map_alloc ({[x := (headers.1,px); y := (headers.2,py)]} :
      gmap Id (sequence_entry Id))) as (η) "[Ha Hrows]".
    iEval (rewrite big_sepM_insert; last by rewrite lookup_singleton_ne) in "Hrows".
    iEval (rewrite big_sepM_singleton) in "Hrows".
    iDestruct "Hrows" as "[Hpx Hpy]".
    iModIntro. iExists γ, η. iSplitL "Hx Hy".
    { rewrite /list_roots !big_sepL_cons big_sepL_nil. by iFrame. }
    iSplitL "Hs Hfault Ha".
    { rewrite state_store. iExists _. iFrame "Hfault". rewrite /sequence_store.
      iFrame "Hs Ha". iPureIntro. by apply pair_consistent. }
    rewrite (pair_evidence _ _ _ _ _ _ _ _ _ First) /row_permission /sequence_type
      /published /payload_fact /=.
    iFrame "Hdx Hdy Hpx Hpy". iPureIntro. split; first by rewrite lookup_insert_eq.
    destruct (decide (cx = cy)) as [Heq|Hne].
    - by rewrite Heq lookup_insert_eq.
    - by rewrite lookup_insert_ne // lookup_singleton_eq.
  Qed.
End Bootstrap.

Section Safety.
  Context `{Countable Id, EqDecision Name}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable h : object_heap Id.
  Variable receivers : duo Id.
  Variable headers : duo (sequence_header Id).
  Variable kinds : duo array_kind.
  Variable rows : duo (list Id).
  Variable a b : Name.
  Local Notation x := receivers.1.
  Local Notation y := receivers.2.
  Local Notation model := (paired_model limit fault receivers).
  Local Notation machine := (named_machine (Name := Name) model).
  Local Notation profile := (profile_of headers kinds).
  Local Notation start := (pair_start h receivers headers kinds rows).
  Local Notation info := (starting_pair rows).
  Local Definition resources : gFunctors :=
    #[invΣ; sequencesΣ Id; ghost_varΣ (machine_state (sequence_state Id) Id)].

  Hypothesis distinct : separate receivers.
  Hypothesis closed : heap_closed h.
  Hypothesis first_row :
    object_at h x (sequence_record headers.1 (Published kinds.1 rows.1)).
  Hypothesis second_row :
    object_at h y (sequence_record headers.2 (Published kinds.2 rows.2)).
  Hypothesis reserved : live h fault.

  (* Both the primitive and effectful dispatch checkers construct
     their derivation over the same initialized pair of receivers. *)
  Theorem pair_from_typing {G} (implementation : G -> runtime_action (sequence_state Id) Id unit)
      methods body c r (φ : outcome Id -> Prop) :
    lower [a;b] [] body = Some c ->
    (∀ γ η δ, typed (Σ := resources) (runtime_layer model implementation methods)
      γ δ objects (sequence_extra fault γ η) (pair_env γ η receivers headers profile [] rows info)
      c (observed (admits fault r))) ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := named_machine (runtime_layer model implementation methods)) NotStuck
      (NamedFrame [(a,x);(b,y)] [] body) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    intros Hlower Htyped Hpost. eapply lift_lowered; first exact Hlower.
    apply (typed_state_adequacy (runtime_layer model implementation methods) objects resources).
    iIntros (δ). iMod (bootstrap_pair h receivers headers kinds rows resources fault
      distinct closed first_row second_row reserved) as (γ η) "(Hroots & Hw & Henv)".
    iModIntro. iExists γ, (sequence_extra fault γ η),
      (pair_env γ η receivers headers profile [] rows info), (observed (admits fault r)).
    iFrame "Hroots Hw Henv". iSplit; first done. iSplit.
    - iPureIntro. apply Htyped.
    - iIntros (after out) "Hr %Hout".
      iDestruct (graph_exit objects resources γ (sequence_extra fault γ η) after out
        with "Hr") as %Hvalid. iPureIntro. split; [by apply Hpost|done].
  Qed.

  Theorem pair_reader_sound methods reader body r (φ : outcome Id -> Prop) :
    (∀ γ η δ, pair_reader_correct (Σ := resources) limit fault γ η δ receivers headers
      profile methods reader) ->
    named_reader mode profile reader a b info body = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := named_machine (runtime_layer model (invoke_callback model) methods)) NotStuck
      (NamedFrame [(a,x);(b,y)] [] body) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    intros Hread. rewrite /named_reader. destruct (lower _ _ _) as [c|] eqn:Hlower; last discriminate.
    rewrite /analyze_reader. destruct (check_scope _ _ _) eqn:Hscope; last discriminate.
    intros Hinfer. apply (pair_from_typing _ _ _ c _ _ Hlower).
    intros γ η δ. eapply (scan_reader_sound mode limit fault γ η δ receivers headers profile
      distinct (pair_classes headers kinds) methods reader (Hread _ _ _) c [] rows info
      CellAliases.empty_memory initial_hints [false;false] [] [] r).
    - by apply start_origins.
    - apply pair_sizes.
    - apply CellFacts.no_memory.
    - by repeat constructor.
    - constructor.
    - done.
    - exact Hinfer.
  Qed.

  Theorem pair_report_entries {G} (select : G -> paired_call) implementation methods body r (φ : outcome Id -> Prop) :
    realizes_labels model select implementation ->
    implements_action (size_action model)
      (size_action (runtime_layer model implementation methods)) ->
    analyze_resolved select mode limit profile a b info body = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := named_machine (runtime_layer model implementation methods)) NotStuck
      (NamedFrame [(a,x);(b,y)] [] body) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    intros Himpl Hsize. rewrite /analyze_resolved. destruct (lower _ _ _) as [c|] eqn:Hlower; last discriminate.
    intros Hinfer. apply (pair_from_typing _ _ _ c _ _ Hlower).
    intros γ η δ. apply (typed_entries model select implementation); [exact Himpl|exact Hsize|].
    exact (analyze_pair_sound mode limit fault γ η δ receivers headers profile
      distinct (pair_classes headers kinds) (resolve_code select c) rows info r (pair_sizes rows) Hinfer).
  Qed.

  Theorem pair_report_resolved {G} (select : G -> paired_call) implementation body r (φ : outcome Id -> Prop) :
    realizes_labels model select implementation ->
    analyze_resolved select mode limit profile a b info body = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := named_machine (callback_layer model implementation)) NotStuck
      (NamedFrame [(a,x);(b,y)] [] body) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    intros Himpl. apply (pair_report_entries select implementation (invoke_length model));
      [done|apply implements_refl].
  Qed.

  Theorem pair_report_bound implementation body r (φ : outcome Id -> Prop) :
    implements_callbacks model implementation ->
    analyze_named_pair mode limit profile a b info body = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := named_machine (with_callbacks model implementation)) NotStuck
      (NamedFrame [(a,x);(b,y)] [] body) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    intros Himpl. rewrite -(ordinary_resolution mode limit profile a b info body).
    by apply (pair_report_resolved id implementation).
  Qed.

  Theorem pair_report_sound body r (φ : outcome Id -> Prop) :
    analyze_named_pair mode limit profile a b info body = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := machine) NotStuck (NamedFrame [(a,x);(b,y)] [] body) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    apply (pair_report_bound (invoke_callback model)). intros f. apply implements_refl.
  Qed.

  Corollary check_pair_sound body value :
    check_pair mode limit profile a b info body value = true ->
    adequate (Λ := machine) NotStuck (NamedFrame [(a,x);(b,y)] [] body) (start,None)
      (λ out σ, out = Returned value ∧ exit_valid objects out σ).
  Proof.
    unfold check_pair. destruct (analyze_named_pair _ _ _ _ _ _ _) as [r|] eqn:Hr;
      last discriminate.
    intros Hvalue. eapply pair_report_sound; first exact Hr.
    intros out Hout. by eapply proves_value_sound.
  Qed.
End Safety.
