From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Methods.

Section LookupSpecial.
  Context `{Countable Id} {W Slot E : Type}.
  Variable m : method_model W Id Slot E.

  (* _PyObject_LookupSpecial binds descriptors even if a later call
     could otherwise have used a direct method plan. The captured object
     has its own lifetime and receives no extra leading argument. *)
  Definition bind_descriptors : method_model W Id Slot E :=
    {| method_attrs := method_attrs m; direct_plan := λ _ _ _, None;
       call_function := call_function m; drop_target := drop_target m |}.

  Lemma bound_success d x f w mid :
    effect_at (descriptor_value (method_attrs m) d x) w (Returned f) mid ->
    effect_at (prepare_target bind_descriptors d x) w (Returned (Target f None)) mid.
  Proof.
    intros Hget. unfold prepare_target. cbn [direct_target bind_descriptors direct_plan].
    eapply chain_success_at; first exact Hget. done.
  Qed.

  Lemma bound_error d x e w mid :
    effect_at (descriptor_value (method_attrs m) d x) w (Raised e) mid ->
    effect_at (prepare_target bind_descriptors d x) w (Raised e) mid.
  Proof.
    intros Hget. unfold prepare_target. cbn [direct_target bind_descriptors direct_plan].
    by apply chain_error_at.
  Qed.
End LookupSpecial.
