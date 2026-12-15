From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Result.
From SnakeEyes.Palladium Require Import Language Typing Sequences Length Callbacks
  Scalars Tactics Measurements Examples.

(* Saving a measurement does not freeze the object. These rules
   expose both simultaneous register values to an arbitrary tail. *)
Theorem list_registers tail φ :
  (∀ γ η δ, typed_regs (Σ := exampleΣ) example_model γ δ objects (sequence_extra 5 γ η)
    (aliases γ η 3 receiver_header ListPayload (receiver_items ++ [3]) (Some StoredLength))
    [3%Z;2%Z] tail (observed φ)) ->
  safe_code ListPayload (measure_twice AppendSelf tail) φ.
Proof.
  intros Htail. apply derive_code_safety. intros γ η δ.
  eapply measure_append; [done|apply Htail].
Qed.

Theorem tuple_registers tail φ :
  (∀ γ η δ, typed_regs (Σ := exampleΣ) example_model γ δ objects (sequence_extra 5 γ η)
    (aliases γ η 3 receiver_header TuplePayload receiver_items (Some (Override 7)))
    [7%Z;2%Z] tail (observed φ)) ->
  safe_code TuplePayload (measure_twice (Install (Override 7)) tail) φ.
Proof.
  intros Htail. apply derive_code_safety. intros γ η δ.
  eapply measure_override; [done|done|apply Htail].
Qed.

Example list_saved_length :
  safe_code ListPayload (measure_twice AppendSelf (ReturnScalar 1)) (λ r, r = Returned 2%Z).
Proof. apply list_registers. intros γ η δ. palladium_step. by iIntros (w) "_". Qed.

Example list_fresh_length :
  safe_code ListPayload (measure_twice AppendSelf (ReturnScalar 0)) (λ r, r = Returned 3%Z).
Proof. apply list_registers. intros γ η δ. palladium_step. by iIntros (w) "_". Qed.

Example tuple_saved_length :
  safe_code TuplePayload (measure_twice (Install (Override 7)) (ReturnScalar 1))
    (λ r, r = Returned 2%Z).
Proof. apply tuple_registers. intros γ η δ. palladium_step. by iIntros (w) "_". Qed.

Example tuple_fresh_length :
  safe_code TuplePayload (measure_twice (Install (Override 7)) (ReturnScalar 0))
    (λ r, r = Returned 7%Z).
Proof. apply tuple_registers. intros γ η δ. palladium_step. by iIntros (w) "_". Qed.

Example branch_on_dynamic_length :
  safe_code TuplePayload classify_length (classified 100%Z 5).
Proof. apply derive_code_safety. intros γ η δ. apply classify_unknown. Qed.
