From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeSegment.
From SnakeEyes.CPython Require Import VectorProbeInstance VectorProbePath.

(* Both enabled cases must complete the byte loop, including the
   load of the copied pointer from the probe's private local. *)
Lemma probe_function : probe_steps EnabledFunction.
Proof.
  refine (exact_segment _ _ (probe_trial EnabledFunction) _ (probe_end EnabledFunction) _ eq_refl).
  vm_compute. repeat split.
Qed.

Lemma probe_null : probe_steps EnabledNull.
Proof.
  refine (exact_segment _ _ (probe_trial EnabledNull) _ (probe_end EnabledNull) _ eq_refl).
  vm_compute. repeat split.
Qed.

Theorem probe_finite s : probe_steps s.
Proof. destruct s; [apply probe_disabled|apply probe_null|apply probe_function]. Qed.
