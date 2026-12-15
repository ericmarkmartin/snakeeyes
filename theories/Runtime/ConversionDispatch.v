From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Indexed Collections
  Sequence IteratorAcquisition ListConversion MappingOutput FastInput ConversionProgram.

Definition fast_diagnostic (W E : Type) := list Z -> E -> W -> E * W.

Section Fast.
  Context {W O E : Type}.
  Variable p : conversion_program W O E.
  Variable base : sequence_ops W O E.
  Variable detail : fast_diagnostic W E.
  Local Notation m := (ConversionProgram.model p).

  Definition fast_base : sequence_ops W O E := {|
    has_slot := has_slot base;
    features := features base;
    apply_sequence := apply_sequence base;
    exact := exact base;
    acquire := acquire base;
    type_error := type_error base;
    replace_error := λ msg old, reported (detail msg old);
    to_list_and_release := to_list_and_release base
  |}.
  Definition fast_model := FastInput.model m fast_base.

  Definition fast_run x msg : program W O E := λ w,
    if fast_input base w x then (Returned x,w)
    else run p (λ _, detail msg) BorrowInput x w.

  Lemma fast_ok x msg :
    shaped p (exact base ListPayload) ->
    implements (fast fast_model x msg) (fast_run x msg).
  Proof.
    intros Hshape w. rewrite /fast_run. destruct (fast_input base w x) eqn:Hinput.
    - exact (exact_at m fast_base x msg w Hinput).
    - have Hrun := run_ok p (λ _, detail msg) BorrowInput x w.
      apply (slow_at m fast_base x msg w _ _ Hinput Hrun).
      intros y Hy. apply (result_shape p (λ _, detail msg) _ BorrowInput x w y _ Hshape).
      apply Hrun. by split.
  Qed.
End Fast.

Record method_program (W O E : Type) := MethodProgram {
  lookup_call : projection -> O -> program W O E;
  report_method : projection -> O -> diagnostic W O E
}.
Arguments MethodProgram {W O E} _ _.
Arguments lookup_call {W O E} _.
Arguments report_method {W O E} _.

Section Mapping.
  Context {W O E : Type}.
  Variable p : conversion_program W O E.
  Variable methods : method_program W O E.
  Variable plain : W -> O -> bool.
  Local Notation m := (ConversionProgram.model p).
  Local Notation explain := (report_method methods).

  Definition callbacks := MappingMethods
    (λ what x, related (lookup_call methods what x))
    (λ what x, diagnosis (explain what x)).

  Definition method_run what x :=
    bind (lookup_call methods what x) (λ raw w,
      if plain w raw then (Returned raw,w) else run p (explain what x) ConsumeInput raw w).

  Lemma method_ok what x :
    implements (invoke m callbacks plain what x) (method_run what x).
  Proof.
    apply bind_ok; first apply related_ok.
    intros raw w. rewrite /effect_at /output_as_list.
    destruct (plain w raw); first done.
    exact (run_ok p (explain what x) ConsumeInput raw w).
  Qed.

  Lemma method_shape what x w y after :
    shaped p plain ->
    invoke m callbacks plain what x w (Returned y) after -> plain after y = true.
  Proof.
    intros Hshape. apply output_exact. intros raw mid _ _ Hrun.
    exact (result_shape p (explain what x) plain ConsumeInput raw mid y after Hshape Hrun).
  Qed.

End Mapping.

Section Projection.
  Context {W O E : Type}.
  Variable p : conversion_program W O E.
  Variable methods : method_program W O E.
  Variable base : collection_model W O E.
  Local Notation m := (ConversionProgram.model p).
  Local Notation cb := (callbacks methods).
  Local Notation is_list := (exact_array base ListPayload).
  Definition mapping_model := MappingOutput.model m cb base.

  Lemma mapping_at what x w :
    let reply := method_run p methods is_list what x w in
    exact_dict base w x = false -> shaped p is_list ->
    effect_at (collect_call mapping_model (Project Mapping what) x) w reply.1 reply.2.
  Proof.
    intros reply Hother Hshape.
    have Hrun := method_ok p methods is_list what x w.
    apply (override_at m cb base what x w _ _ Hother Hrun).
    intros y Hy. apply (method_shape p methods is_list what x w y _ Hshape). apply Hrun. by split.
  Qed.
End Projection.
