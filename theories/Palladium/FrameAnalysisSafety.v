From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed SequenceStorage Length.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Resources Typing Sequences Length Initialization
  Named Lowering Analysis Infer InferAdequacy ReturnObject FrameSafety FrameSequences NamedFrames
  FrameAnalysis FrameFacts ObjectSound CallerSound FrameSound.

Section Adequacy.
  Context `{Countable Id, EqDecision Name}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable h : object_heap Id.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable name arg : Name.
  Local Notation model := (sequence_model limit fault).
  Local Notation machine := (named_linked_machine (Name := Name) model).
  Local Notation start := (sequence_start h x header family items).
  Local Notation info := (starting_facts items).
  Local Notation go body next := (apply_named [(name,x)] body arg next).
  Local Definition resources : gFunctors :=
    #[invΣ; sequencesΣ Id; ghost_varΣ bool;
      ghost_varΣ (machine_state (result_world (sequence_state Id) Id) Id);
      ghost_varΣ (machine_state (sequence_state Id) Id)].

  Hypothesis closed : heap_closed h.
  Hypothesis receiver : object_at h x (sequence_record header (Published family items)).
  Hypothesis reserved : live h fault.

  Section Shared.
    Variable methods : length_slot -> runtime_action (sequence_state Id) Id (length_value limit).
    Variable read : object_reader.
    Variable unknown_read : option report.
    Variable paths : array_kind -> read_step.
    Local Notation active := (runtime_layer model (hook_action fault) methods).
    Local Notation linked := (named_linked_machine (Name := Name) active).

    Theorem linked_paths_sound (steps : object_step) body next rows r (φ : outcome Id -> Prop) :
      (∀ γ η δ, object_paths_correct (Σ := resources) limit fault γ η δ x header family methods steps) ->
      (∀ γ η ε, root_measurement (Σ := resources) limit fault γ η ε methods unknown_read) ->
      (∀ γ η ε, caller_paths_correct (Σ := resources) limit fault γ η ε methods paths) ->
      item_marks x items rows ->
      analyze_linked_paths mode family steps unknown_read paths name arg info rows body next = Some r ->
      (∀ out, admits fault r out -> φ out) ->
      adequate (Λ := linked) NotStuck (go body next) (inl ((start,None),None))
        (caller_exit objects (λ out _, φ out)).
    Proof.
      intros Hread Hroot Hpaths Hmarks. unfold analyze_linked_paths.
      destruct (lower [name] [] body) as [c|] eqn:Hlower; last discriminate.
      destruct (lower [arg] [] next) as [k|] eqn:Hnext; last discriminate.
      intros Hinfer Hpost. eapply lift_frames; [exact Hlower|exact Hnext|].
      eapply (linked_sequence_returns fault h x header family items resources active c k
        (λ _ _, observed (admits fault r))); [exact closed|exact receiver|exact reserved| |].
      - intros γ η δ ε.
        exact (analyze_frame_paths_sound mode limit fault γ η δ ε methods unknown_read paths steps
          x header family items info rows c k r (Hread γ η δ) (Hroot γ η ε) (Hpaths γ η ε)
          Hmarks eq_refl Hinfer).
      - iIntros (γ η after out) "_ %Hout". by iPureIntro; apply Hpost.
    Qed.

    Theorem linked_report_sound body next rows r (φ : outcome Id -> Prop) :
      (∀ γ η, object_read_correct (Σ := resources) limit fault γ η x header family methods read) ->
      (∀ γ η ε, root_measurement (Σ := resources) limit fault γ η ε methods unknown_read) ->
      (∀ γ η ε, caller_paths_correct (Σ := resources) limit fault γ η ε methods paths) ->
      item_marks x items rows ->
      analyze_linked mode family read unknown_read paths name arg info rows body next = Some r ->
      (∀ out, admits fault r out -> φ out) ->
      adequate (Λ := linked) NotStuck (go body next) (inl ((start,None),None))
        (caller_exit objects (λ out _, φ out)).
    Proof.
      intros Hread. apply (linked_paths_sound (one_object_read read)).
      intros γ η δ. by apply one_object_path.
    Qed.
  End Shared.

  Theorem frames_report_sound body next rows r (φ : outcome Id -> Prop) :
    item_marks x items rows ->
    analyze_named_frames mode limit family name arg info rows body next = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := machine) NotStuck (go body next) (inl ((start,None),None))
      (caller_exit objects (λ out _, φ out)).
  Proof.
    apply (linked_report_sound (invoke_length model) (primitive_object_read limit)
      (unknown_length limit) (primitive_paths limit)).
    - intros γ η. apply primitive_object_correct.
    - intros γ η ε. apply primitive_root_measurement.
    - intros γ η ε. apply primitive_caller.
  Qed.

  Corollary analyze_named_frames_sound body next r :
    analyze_named_frames mode limit family name arg info (Some (alias_bits x items)) body next =
      Some r ->
    adequate (Λ := machine) NotStuck (go body next) (inl ((start,None),None))
      (caller_exit objects (λ out _, admits fault r out)).
  Proof.
    intros Hr. eapply frames_report_sound; [|exact Hr|done]. by apply exact_marks.
  Qed.

  Corollary check_frames_sound body next value :
    check_frames mode limit family name arg info (Some (alias_bits x items)) body next value = true ->
    adequate (Λ := machine) NotStuck (go body next) (inl ((start,None),None))
      (caller_exit objects (λ out _, out = Returned value)).
  Proof.
    unfold check_frames. destruct (analyze_named_frames _ _ _ _ _ _ _ _ _) as [r|] eqn:Hr;
      last discriminate.
    intros Hvalue. eapply frames_report_sound; [|exact Hr|]; first by apply exact_marks.
    intros out Hout. by eapply proves_value_sound.
  Qed.
End Adequacy.
