From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack.
From SnakeEyes.Palladium Require Import Lockstep StackWP StackRuns ForcedSteps ForcedStack
  RecursiveModel RecursiveBody RecursiveSteps.

Local Notation trace := (forced (stack_sequence next_program)).
Local Notation run := (nsteps (Λ := stack_language next_program)).
Local Notation start := (Dispatching 3 [2] []).

Definition frame_cost leaf := 6 + unwind_cost (leaf_result leaf).

Lemma next_return ks n leaf :
  trace (frame_cost leaf * S n + 2) (Dispatching 3 [2] ks) (Countdown n leaf,None)
    (Returning (leaf_result leaf) ks) (Countdown 0 leaf,pending (leaf_result leaf)).
Proof.
  induction n as [|n IH] in ks |- *.
  - replace (frame_cost leaf * 1 + 2) with
      (6 + (2 + unwind_cost (leaf_result leaf))) by (unfold frame_cost; lia).
    eapply forced_append; first apply next_descend.
    eapply forced_append; first apply next_leaf. apply next_unwind.
  - replace (frame_cost leaf * S (S n) + 2) with
      (6 + ((frame_cost leaf * S n + 2) + unwind_cost (leaf_result leaf)))
        by (rewrite Nat.mul_succ_r; unfold frame_cost; lia).
    eapply forced_append; first apply next_descend.
    eapply forced_append; first apply IH. apply next_unwind.
Qed.

(* Exact, including the final transfer out of the empty stack. *)
Theorem next_countdown_trace n leaf k out σ :
  run k ([start],(Countdown n leaf,None)) [] ([CallStack.Finished out],σ) <->
    k = frame_cost leaf * S n + 3 ∧ out = leaf_result leaf ∧
    σ = (Countdown 0 leaf,pending (leaf_result leaf)).
Proof.
  apply (forced_exact (stack_sequence next_program)).
  replace (frame_cost leaf * S n + 3) with ((frame_cost leaf * S n + 2) + 1) by lia.
  eapply forced_append; first apply next_return. apply force_finish.
Qed.

(* Forcing arbitrarily long prefixes, including their actual growing
   stack, excludes finite returns independently of the specification. *)
Theorem next_grows n :
  trace (6 * n) start (Endless,None)
    (Dispatching 3 [2] (replicate n next_save)) (Endless,None).
Proof.
  induction n as [|n IH]; first constructor.
  rewrite Nat.mul_succ_r. eapply forced_append; first exact IH.
  apply (next_descend (replicate n next_save) Endless).
Qed.

Corollary next_growing_trace n :
  run (6 * n) ([start],(Endless,None)) []
    ([Dispatching 3 [2] (replicate n next_save)],(Endless,None)).
Proof. apply (forced_run (stack_sequence next_program)), next_grows. Qed.

Theorem next_no_return k out σ :
  ¬ run k ([start],(Endless,None)) [] ([CallStack.Finished out],σ).
Proof.
  intros Hrun.
  destruct (forced_suffix (stack_sequence next_program) _ _ _ _ _ _ out _
    (next_grows (S k)) Hrun) as (left & Hcost & _). lia.
Qed.

(* A complete characterization of the runtime-independent call
   relation. The recursion equation alone cannot prove Endless empty. *)
Theorem next_completed w out after :
  call next_calls 3 [2] w out after <->
    ∃ n leaf, w = Countdown n leaf ∧ out = leaf_result leaf ∧ after = Countdown 0 leaf.
Proof.
  rewrite /next_calls -call_termination. split.
  - intros [k Hrun]. destruct w as [|n leaf].
    + by apply next_no_return in Hrun.
    + apply next_countdown_trace in Hrun as (_ & -> & [= ->]). by exists n, leaf.
  - intros (n & leaf & -> & -> & ->).
    exists (frame_cost leaf * S n + 3). by apply next_countdown_trace.
Qed.
