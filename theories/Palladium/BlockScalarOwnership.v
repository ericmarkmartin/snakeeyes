From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop Length NativeStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEffects ExpressionMachine ExpressionOwnership
  ExpressionBoundary ExpressionFrame StackProgram SortServices SortOperations Block BlockTyping
  BlockBody BlockProgram BlockWitness BlockScalar BlockScalarRuns
  SavedGlobalModel SavedGlobalProgram BoxedModel BoxedHeap BoxedProgram BoxedSupport.

Section Ownership.
  Context `{!objectsG Σ nat, !ghost_varG Σ (machine_state binding_state nat)}.
  Variable γ : object_names.
  Variable strategy : length_strategy.
  Variable mode : length_mode.
  Local Notation api := (length_interface strategy mode).
  Local Notation extra := (integer_extra γ).
  Local Notation inputs := (body_inputs length_args).
  Local Notation needs l := (services api target_table l γ integer_heap (private_roots extra)).
  Local Notation sites := (block_services api target_table γ integer_heap (private_roots extra)).

  Lemma save_measure_sites policy timing w :
    needs inputs policy [] (save_measure timing) w.
  Proof.
    destruct timing; eapply services_local with (v:=ObjectValue 2); try done.
    - apply services_length; [exact (length_scalar γ false mode)|done].
    - apply services_length; [exact (length_scalar γ false mode)|done].
    - eapply services_boxed with (ints:=cached_ints).
      + exact (length_scalar γ false mode).
      + done.
      + exact (length_cache γ false mode).
      + done.
  Qed.

  (* No assumption about the receiver's current size. The witness
     for the saved scalar came from the earlier measurement. *)
  Lemma return_measure_sites policy timing n value w :
    needs (value :: saved_value timing n :: inputs) policy [] (return_measure timing) w.
  Proof.
    destruct timing.
    - eapply services_local with (v:=saved_value BoxSaved n); first done.
      eapply services_box_length with (ints:=cached_ints) (n:=n).
      + done.
      + exact (length_cache γ false mode).
      + done.
    - eapply services_local with (v:=ObjectValue 2); first done.
      eapply services_boxed with (ints:=cached_ints).
      + exact (length_scalar γ false mode).
      + done.
      + exact (length_cache γ false mode).
      + done.
    - by apply no_services.
  Qed.

  Lemma length_block_services w :
    sites SharedCalls (length_segments strategy) inputs w.
  Proof.
    eapply services_save with
      (r:=tagged_exit (saved_value strategy) (first_length strategy mode w)) (t:=w).
    - eapply exact_segment with (locals:=snapshot_args) (e:=first_expression strategy).
      + by destruct strategy.
      + apply save_length.
    - apply save_measure_sites.
    - intros saved Hsaved. destruct (first_length strategy mode w) as [n|e]; last done.
      injection Hsaved as <-. split; first by apply no_services.
      intros value t Hstep. apply return_measure_sites.
  Qed.

  Lemma length_block_ready key f xs w :
    length_select f xs w = PythonFrame key ->
    block_ready api (length_blocks strategy) (length_semantics strategy mode)
      γ integer_heap extra key f xs w.
  Proof.
    intros Hsel. apply length_python in Hsel. destruct key; destruct Hsel as [-> ->].
    - apply (block_on_stack length_select (boxed_api mode) (length_blocks strategy)
        (callbacks (reject_call 7)) _ _ _ _ _ _ _ (length_segments strategy)).
      + apply checked_length_block.
      + constructor; first by exists (global_plain [16]).
        constructor; [by exists (global_plain [])|done].
      + apply length_block_services.
    - apply (block_on_stack length_select (boxed_api mode) (length_blocks strategy)
        (callbacks (reject_call 7)) _ _ _ _ _ _ _
        (ReturnCode [ReadLocal 0;LoadNameLiteral 0;LookupAttribute])).
      + done.
      + constructor; first by exists (global_plain [15]).
        constructor; [by exists (global_plain [])|done].
      + cbn [block_services]. eapply services_local with (v:=ObjectValue 2); first done.
        eapply services_name with (x:=13); first done. split; last done.
        intros _. exact (length_switch_support γ false mode _ _).
  Qed.
End Ownership.
