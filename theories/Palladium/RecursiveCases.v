From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects ExpressionFrame
  StackWP StackGraph RecursiveModel RecursiveBody RecursiveSafety RecursiveRuns.

Local Notation machine := (stack_language next_program).
Local Notation start := (Dispatching 3 [2] []).

(* The universal operational postcondition is exact. Existence of a
   final state in the reverse direction is never assumed. *)
Theorem next_adequacy w post :
  adequate (Λ := machine) NotStuck start (w,None) post <->
    ∀ n leaf, w = Countdown n leaf ->
      post (leaf_result leaf) (Countdown 0 leaf,pending (leaf_result leaf)).
Proof.
  split.
  - intros Hsafe n leaf ->. apply (adequate_result _ _ _ _ Hsafe []).
    apply erased_steps_nsteps. exists (frame_cost leaf * S n + 3), [].
    by apply next_countdown_trace.
  - intros Hpost. apply adequate_alt. intros threads [after err] Hrun.
    destruct (proj1 (adequate_alt _ _ _ _) (next_safe w) _ _ Hrun) as [Hresult Hsafe].
    split; last done. intros out rest Hdone.
    destruct (Hresult _ _ Hdone) as [He [Hcall _]]. simpl in *.
    apply next_completed in Hcall as (n & leaf & -> & -> & ->). subst err.
    exact (Hpost n leaf eq_refl).
Qed.

Corollary next_echo_safe n :
  adequate (Λ := machine) NotStuck start (Countdown n CallEcho,None)
    (λ out σ, out = Returned 2 ∧ σ = (Countdown 0 CallEcho,None)).
Proof. apply next_adequacy. by intros k leaf [= _ <-]. Qed.

Corollary next_bad_safe n :
  adequate (Λ := machine) NotStuck start (Countdown n BadCall,None)
    (λ out σ, out = Raised 7 ∧ σ = (Countdown 0 BadCall,Some 7)).
Proof. apply next_adequacy. by intros k leaf [= _ <-]. Qed.

Corollary next_endless_safe :
  adequate (Λ := machine) NotStuck start (Endless,None) (λ _ _, False).
Proof. apply next_adequacy. by intros k leaf. Qed.

(* Compressing a completed call preserves its answer. An evaluator
   that treats the whole nested call as one atomic instruction needs
   an additional progress premise. Endless has no such answer. *)
Theorem next_source_required w post :
  evaluate_return next_effective next_pool (body_locals (next_bodies tt) [2])
      Required forward_next w post <->
    ∃ n leaf, w = Countdown n leaf ∧
      post (tagged_exit ObjectValue (leaf_result leaf)) (Countdown 0 leaf).
Proof.
  rewrite /next_effective evaluate_next. split.
  - intros [(r & after & Hrun) Hpost]. specialize (Hpost r after Hrun).
    apply next_enter in Hrun. change (call next_calls 3 [2] w r after) in Hrun.
    apply next_completed in Hrun as (n & leaf & -> & -> & ->).
    exists n, leaf. by destruct leaf.
  - intros (n & leaf & -> & Hpost). split.
    + exists (leaf_result leaf), (Countdown 0 leaf). apply next_enter.
      apply (proj2 (next_completed _ _ _)). by exists n, leaf.
    + intros r after Hrun. apply next_enter in Hrun.
      apply (proj1 (next_completed _ _ _)) in Hrun as (k & target & [= _ <-] & -> & ->).
      by destruct leaf.
Qed.

Example next_endless_atomic post :
  ¬ evaluate_return next_effective next_pool (body_locals (next_bodies tt) [2])
      Required forward_next Endless post.
Proof. rewrite next_source_required. by intros (n & leaf & Hbad & _). Qed.
