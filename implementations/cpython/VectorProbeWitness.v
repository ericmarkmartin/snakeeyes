From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeSegment NativeStart.
From SnakeEyes.CPython Require Import Probe VectorProbe VectorProbeInstance VectorProbePath.

(* Both enabled cases must complete the byte loop, including the
   load of the copied pointer from the probe's private local. *)
Lemma probe_function : probe_certificate EnabledFunction.
Proof.
  refine (exact_stable _ _ (probe_trial EnabledFunction) _ (probe_isolated_end EnabledFunction) _ eq_refl).
  vm_compute. repeat split.
Qed.

Lemma probe_null : probe_certificate EnabledNull.
Proof.
  refine (exact_stable _ _ (probe_trial EnabledNull) _ (probe_isolated_end EnabledNull) _ eq_refl).
  vm_compute. repeat split.
Qed.

Theorem probe_certified s : probe_certificate s.
Proof. destruct s; [apply probe_disabled|apply probe_null|apply probe_function]. Qed.

(* The finite lookup proof is independent of all later bindings,
   including helpers installed at previously unbound addresses. *)
Theorem probe_finite_at s σ :
  probe_link 192 448 368 464 σ ->
  advances (vector_probe 192 probe_object) (entry_state σ (probe_heap s))
    (of_val (val_of_loc (pointer (probe_target s))))
    (entry_state σ (probe_end s).(st_heap)).
Proof.
  intros H. exact (proj2 (probe_certified s) _ (probe_included σ H)).
Qed.

Theorem probe_finite s : probe_steps s.
Proof. exact (probe_finite_at s _ (probe_code s)). Qed.
