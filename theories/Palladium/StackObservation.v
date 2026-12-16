From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects CallStack.
From SnakeEyes.Palladium Require Import StackWP StackRuns.

(* Read the postcondition of an actual completed execution. A safety
   proof alone does not imply that the stack reaches such an exit. *)
Lemma stack_observe {W Id E Frame Native C K : Type}
    (p : procedures W Id E Frame Native C K) q σ φ out after :
  adequate (Λ:=stack_language p) NotStuck q σ φ ->
  stack_terminates p q σ out after -> φ out (after,pending out).
Proof.
  intros Hsafe [n Hrun].
  refine (adequate_result _ _ _ _ Hsafe [] (after,pending out) out _).
  apply erased_steps_nsteps. by exists n, [].
Qed.
