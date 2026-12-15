From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed SequenceStorage Length.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Resources Typing Safety Sequences Length
  Initialization Named Lowering Correspondence Analysis Infer InferSound.

Definition starting_facts {Id} (items : list Id) :=
  Facts (Some (length items)) (Some StoredLength).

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
  Variable name : Name.
  Local Notation model := (sequence_model limit fault).
  Local Notation machine := (named_machine (Name := Name) model).
  Local Notation start := (sequence_start h x header family items).
  Local Notation info := (starting_facts items).
  Local Definition resources : gFunctors :=
    #[invΣ; sequencesΣ Id; ghost_varΣ (machine_state (sequence_state Id) Id)].

  Hypothesis closed : heap_closed h.
  Hypothesis receiver : object_at h x (sequence_record header (Published family items)).
  Hypothesis reserved : live h fault.

  Theorem named_paths_sound
      (methods : length_slot -> runtime_action (sequence_state Id) Id (length_value limit))
      read body r (φ : outcome Id -> Prop) :
    (∀ γ η δ, paths_correct (Σ := resources) limit fault γ η δ x header family methods read) ->
    named_paths mode family read name info body = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := named_machine (runtime_layer model (hook_action fault) methods))
      NotStuck (NamedFrame [(name,x)] [] body) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    intros Hread. unfold named_paths. destruct (lower _ _ _) as [c|] eqn:Hlower; last discriminate.
    unfold analyze_paths. destruct (Scope.check_scope _ _ _) eqn:Hscope; last discriminate.
    intros Hinfer Hpost. eapply lift_lowered; first exact Hlower.
    apply (typed_state_adequacy _ objects resources).
    iIntros (δ). iMod (bootstrap_sequence fault h x header family items resources
      closed receiver reserved) as (γ η) "(Hroots & Hw & Henv)".
    iModIntro. iExists γ, (sequence_extra fault γ η),
      (initial γ η x header family items (Some StoredLength)), (observed (admits fault r)).
    iFrame "Hroots Hw Henv". iSplit; first done. iSplit.
    - iPureIntro. exact (infer_paths_sound mode limit fault γ η δ x header family methods read
        (Hread _ _ _) c 0 items info [] [] r Hscope eq_refl ltac:(constructor) Hinfer).
    - iIntros (after out) "Hw %Hout".
      iDestruct (graph_exit objects resources γ (sequence_extra fault γ η) after out with "Hw")
        as %Hvalid. iPureIntro. split; [by apply Hpost|done].
  Qed.

  Theorem named_with_sound
      (methods : length_slot -> runtime_action (sequence_state Id) Id (length_value limit))
      read body r (φ : outcome Id -> Prop) :
    (∀ γ η δ, read_correct (Σ := resources) limit fault γ η δ x header family methods read) ->
    named_with mode family read name info body = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := named_machine (runtime_layer model (hook_action fault) methods))
      NotStuck (NamedFrame [(name,x)] [] body) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    intros Hread. apply (named_paths_sound methods (one_read read)).
    intros γ η δ. apply one_path. apply Hread.
  Qed.

  Theorem named_report_sound body r (φ : outcome Id -> Prop) :
    analyze_named mode limit family name info body = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := machine) NotStuck (NamedFrame [(name,x)] [] body) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    apply (named_with_sound (invoke_length model) (primitive_read limit)).
    intros γ η δ. apply primitive_correct.
  Qed.

  Corollary analyze_named_sound body r :
    analyze_named mode limit family name info body = Some r ->
    adequate (Λ := machine) NotStuck (NamedFrame [(name,x)] [] body) (start,None)
      (λ out σ, admits fault r out ∧ exit_valid objects out σ).
  Proof. intros Hr. by apply (named_report_sound _ _ _ Hr). Qed.

  Corollary check_value_sound body value :
    check_value mode limit family name info body value = true ->
    adequate (Λ := machine) NotStuck (NamedFrame [(name,x)] [] body) (start,None)
      (λ out σ, out = Returned value ∧ exit_valid objects out σ).
  Proof.
    unfold check_value. destruct (analyze_named _ _ _ _ _ _) as [r|] eqn:Hr; last discriminate.
    intros Hvalue. eapply named_report_sound; first exact Hr.
    intros out Hout. by eapply proves_value_sound.
  Qed.
End Adequacy.
