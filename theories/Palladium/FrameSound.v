From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer ReturnObject FrameAnalysis FrameFacts ObjectSound InferSound
  FrameTyping CallerSound.

Section Live.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation post r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).

  (* The primitive runtime can always inspect a live object's
     effective length, even if the caller lacks a published row. *)
  Lemma primitive_root_measurement :
    root_measurement limit fault γ η δ (invoke_length model) (unknown_length limit).
  Proof.
    intros Γ i r Hi [= <-]. destruct (lookup_lt_is_Some_2 _ _ Hi) as [x Hx].
    eapply TyLength with (x := x); first done.
    eapply typed_by_contract with (P := λ _, True); first apply length_contract.
    - by iIntros (w) "_ _".
    - iIntros (w out after _ Hstep) "_". apply size_exact in Hstep as [-> _].
      iPureIntro. apply unknown_sound.
  Qed.

  Theorem live_sound body Γ r :
    check_scope (length (names Γ)) 0 body = true ->
    infer_live limit body = Some r -> typed model γ δ objects aux Γ body (post r).
  Proof.
    exact (infer_live_checked limit fault γ η δ (invoke_length model) (unknown_length limit)
      body Γ r primitive_root_measurement).
  Qed.
End Live.

Section Frames.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ ε : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation core := (graph_runtime objects γ id aux).
  Local Notation post r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).
  Local Notation ready := (caller_ready model γ ε objects aux).

  Section Shared.
    Variable methods : length_slot -> runtime_action (sequence_state Id) Id (length_value limit).
    Variable read : object_reader.
    Variable unknown_read : option report.
    Variable paths : array_kind -> read_step.
    Local Notation active := (runtime_layer model (hook_action fault) methods).

    Theorem analyze_frame_paths_sound (steps : object_step) x header family items info rows body next r :
      object_paths_correct limit fault γ η δ x header family methods steps ->
      root_measurement limit fault γ η ε methods unknown_read ->
      caller_paths_correct limit fault γ η ε methods paths ->
      item_marks x items rows -> predicts_count items (stored_count info) ->
      analyze_frame_paths mode family steps unknown_read paths info rows body next = Some r ->
      linked_typed active γ δ ε objects aux
        (initial γ η x header family items (known_slot info)) body next (post r).
    Proof.
      intros Hread Hlive Hpaths Hmarks Hcount. rewrite /analyze_frame_paths.
      destruct (analyze_object_paths _ _ _ _ _ _) as [a|] eqn:Hobj; last discriminate.
      intros Hcaller. split; first done. exists (tracked_result fault x γ η a). split.
      - exact (analyze_object_paths_sound mode limit fault γ η δ x header family methods
          steps items info rows body a Hread Hmarks Hcount Hobj).
      - split.
        + iIntros (w y) "Hw [_ Hrow]".
          by iApply (caller_sound_with mode limit fault γ η ε methods unknown_read paths
            a next r Hlive Hpaths Hcaller with "Hw Hrow").
        + iIntros (w e) "%Herror". destruct Herror as [He ->].
          iPureIntro. split; last done. by eapply caller_error_with.
    Qed.

    Theorem analyze_frames_with_sound x header family items info rows body next r :
      object_read_correct limit fault γ η x header family methods read ->
      root_measurement limit fault γ η ε methods unknown_read ->
      caller_paths_correct limit fault γ η ε methods paths ->
      item_marks x items rows -> predicts_count items (stored_count info) ->
      analyze_frames_with mode family read unknown_read paths info rows body next = Some r ->
      linked_typed active γ δ ε objects aux
        (initial γ η x header family items (known_slot info)) body next (post r).
    Proof.
      intros Hread. apply (analyze_frame_paths_sound (one_object_read read)).
      by apply one_object_path.
    Qed.
  End Shared.

  Lemma primitive_caller :
    caller_paths_correct limit fault γ η ε (invoke_length model) (primitive_paths limit).
  Proof. intros y header family. apply one_path, primitive_correct. Qed.

  Lemma caller_error a next r :
    analyze_caller mode limit a next = Some r -> may_error a = true -> exceptional r = true.
  Proof. apply caller_error_with. Qed.

  Lemma caller_sound a next r :
    analyze_caller mode limit a next = Some r ->
    ∀ w y, core w None -∗ carries γ η (delivers_shape a) w y -∗ ready next (post r) w y.
  Proof.
    apply (caller_sound_with mode limit fault γ η ε (invoke_length model)
      (unknown_length limit) (primitive_paths limit)); [apply primitive_root_measurement|apply primitive_caller].
  Qed.

  Theorem analyze_frames_sound x header family items info rows body next r :
    item_marks x items rows -> predicts_count items (stored_count info) ->
    analyze_frames mode limit family info rows body next = Some r ->
    linked_typed model γ δ ε objects aux
      (initial γ η x header family items (known_slot info)) body next (post r).
  Proof.
    apply (analyze_frames_with_sound (invoke_length model) (primitive_object_read limit)
      (unknown_length limit) (primitive_paths limit));
      [apply primitive_object_correct|apply primitive_root_measurement|apply primitive_caller].
  Qed.
End Frames.
