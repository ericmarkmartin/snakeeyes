From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Result Effects Length.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEffects ExpressionFrame
  ExpressionMachine ExpressionBoundary FrameBoxing SortServices SortOperations
  Block BlockTyping BlockWitness SavedGlobalModel SavedGlobalProgram
  BoxedModel BoxedHeap BoxedSupport BlockScalar BlockScalarRuns BlockLengthService
  NestedMeasure NestedExpanded.

Section Services.
  Context `{!objectsG Σ nat, !ghost_varG Σ (machine_state binding_state nat)}.
  Variable γ : object_names.
  Variable mode : length_mode.
  Local Notation extra := (integer_extra γ).
  Local Notation roots := (private_roots extra).
  Local Notation actual := (nested_api Expanded mode).
  Local Notation tag := (saved_value BoxSaved).

  (* When the entry is a full Python frame, the measurement
     precedes a shared-stack request. A successful response can
     arrive in any world, with or without an alias of x. *)
  Lemma expanded_services x w :
    block_services actual nested_pool γ integer_heap roots SharedCalls
      (length_segments BoxSaved) (body_inputs [3;x]) w.
  Proof.
    eapply services_save with
      (r:=tagged_exit tag (measure_result mode x w)) (t:=w).
    - eapply exact_segment with (locals:=nested_arguments x) (e:=first_expression BoxSaved).
      + done.
      + apply expanded_read.
    - eapply services_local with (v:=ObjectValue x); first done.
      apply services_length; [exact (length_scalar γ false mode)|done].
    - intros saved Hsaved. destruct (measure_result mode x w) as [n|e]; last done.
      injection Hsaved as <-. split; first by apply no_services.
      intros item t Hitem. cbn [block_services].
      eapply services_local with (v:=tag n); first done.
      eapply services_box_length with (ints:=cached_ints) (n:=n).
      + done.
      + exact (length_cache γ false mode).
      + done.
  Qed.

  Variable profile : measurement_profile.
  Local Notation api := (nested_api profile mode).
  Local Notation sites table inputs :=
    (services api table inputs γ integer_heap roots SharedCalls).

  Lemma nested_size_contract : scalar_contract γ integer_heap extra api.
  Proof.
    destruct profile.
    - exact (length_scalar γ false mode).
    - intros δ. exact (measure_size_spec γ mode δ).
    - intros δ. exact (measure_size_spec γ mode δ).
  Qed.

  Definition measured_ops := [ReadLocal 0;MeasureLength;MakeInteger].
  Definition dynamic_ops := [LoadNameLiteral 0;ResolveGlobal;ReadLocal 0;InvokeObject 1].

  Lemma measured_services table x w :
    sites table (body_inputs [x]) [] measured_ops w.
  Proof.
    eapply services_local with (v:=ObjectValue x); first done.
    eapply services_boxed with (ints:=cached_ints).
    - apply nested_size_contract.
    - by destruct profile.
    - destruct profile; exact (length_cache γ false mode).
    - done.
  Qed.

  Lemma dynamic_services w :
    sites target_table (body_inputs [2]) [] dynamic_ops w.
  Proof.
    eapply services_name with (x:=12); first done. split.
    - intros _. destruct profile; exact (length_target_support γ false mode _ _).
    - intros. by apply no_services.
  Qed.

  Lemma trigger_services w :
    sites trigger_table (body_inputs [2]) [] [ReadLocal 0;LoadNameLiteral 0;LookupAttribute] w.
  Proof.
    eapply services_local with (v:=ObjectValue 2); first done.
    eapply services_name with (x:=13); first done. split; last done.
    intros _. destruct profile; exact (length_switch_support γ false mode _ _).
  Qed.
End Services.
