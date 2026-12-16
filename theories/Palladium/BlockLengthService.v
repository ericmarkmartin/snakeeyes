From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length Boxing Interop.
From SnakeEyes.Iris Require Import Contract Publication Ownership Size Effects Boxing.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionBoundary
  ScalarClosure ScalarService TransitionDispatch ScalarDispatch
  SavedGlobalModel BoxedModel BoxedHeap BoxedProgram BoxedSupport
  BlockScalar BlockScalarRaw BlockLengthSlot.

Section Services.
  Context `{!objectsG Σ nat, !ghost_varG Σ (machine_state binding_state nat)}.
  Variable γ : object_names.
  Variable mode : length_mode.
  Local Notation extra := (integer_extra γ).
  Local Notation hold := (root γ).
  Local Notation runtime := (graph_runtime integer_heap γ id extra).
  Local Notation handle := (logical_handle hold).
  Local Notation action := (measure_action mode).
  Local Notation scalar := (length_value 1000).
  Local Notation make := (box_length (max:=1000) cached_ints).

  Lemma saved_method_ready w :
    scalar_ready (length_interface BoxSaved mode) 1000 γ integer_heap extra saved_closure 2 w.
  Proof.
    split.
    - constructor; first by exists (global_plain [16]).
      constructor; first by exists (global_plain []).
      constructor; [by exists (global_plain [4;11])|done].
    - split.
      + exists raw_segments. split; first done. exact (raw_services mode γ w).
      + intros r t Hr. apply (measure_closure_at mode w) in Hr as [-> _].
        apply measure_closure_range.
  Qed.

  (* One selected implementation comes from checked Palladium code.
     The other uses an ordinary unary service of the runtime. *)
  Lemma measure_selected slot :
    transition_selected runtime hold measure_lookup (Some slot) (measure_handler mode slot).
  Proof.
    destruct slot.
    - apply scalar_selected. intros x w Hsel.
      unfold measure_lookup in Hsel. destruct (Nat.eqb_spec x 2) as [->|]; last done.
      apply saved_method_ready.
    - intros δ. iApply select_unary. iApply (length_scalar γ false mode δ).
  Qed.

  Lemma measure_total :
    transition_selected runtime hold measure_lookup None
      (missing_action (R:=scalar) measure_missing).
  Proof.
    apply (scalar_missing γ integer_heap extra 1000 measure_lookup 18).
    - intros x w _. by exists (global_plain []).
    - by intros x w _; iIntros "$".
  Qed.

  Theorem measure_size_spec δ :
    ⊢ generic_size_spec 1000 measure_lookup measure_missing (measure_handler mode)
      (physical δ runtime) handle (transition_binding δ action).
  Proof.
    apply size_from_slots; [apply measure_selected|apply measure_total].
  Qed.

  Theorem measure_boxed_spec δ :
    ⊢ boxed_size_spec cached_ints (physical δ runtime) hold handle action
      (chain_binding (transition_binding δ action) (operation_entry make δ)).
  Proof.
    iApply (from_size with "[] []").
    - iApply measure_size_spec.
    - iApply (length_cache γ false mode δ).
  Qed.
End Services.
