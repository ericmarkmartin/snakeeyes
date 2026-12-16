From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length CallStack Participants.
From SnakeEyes.Palladium Require Import Lockstep Expression ExpressionMachine ExpressionEffects
  ExpressionFrame ExpressionTransition FrameControl FrameSteps StackWP ForcedSteps ForcedStack ForcedFrame
  SavedGlobalModel BoxedModel BoxedHeap SortExamples SortOutcomes StackRuns
  CacheMachine CacheSites CacheRuns CacheSafety.

From SnakeEyes.Palladium Require Export ForcedSafety.

Section Miss.
  Variable v : cache_state.
  Local Notation p := (cache_program RequireHit OutOfMemory).
  Local Notation start := (Dispatching 10 [8;2] []).
  Local Notation target := (FrameCode use_table (body_inputs [8;2])
    (Evaluating [ScalarValue 300;ObjectValue 8] [MakeInteger;InvokeObject 1])).
  Local Notation blocked := (Executing (inl target) []).
  Local Ltac push x := eapply force_python;
    [eapply unique_instruction with (out:=Returned (ObjectValue x)) (after:=v); done|].

  (* Dispatch, two local reads, then a successful scalar length. *)
  Lemma cache_miss_prefix :
    forced (stack_sequence p) 4 start (v,None) blocked (v,None).
  Proof.
    apply force_dispatch. push 8. push 2. eapply force_python.
    - eapply unique_instruction; [done|exact (measured_here RequireHit OutOfMemory 8 2 v)].
    - constructor.
  Qed.

  Theorem cache_miss_stuck post :
    ¬ adequate (Λ:=stack_language p) NotStuck start (v,None) post.
  Proof.
    eapply blocked_instruction; [exact cache_miss_prefix|done|].
    intros r after Hrun. by apply lift_value_exact in Hrun as (? & Hbad & _).
  Qed.
End Miss.

(* For a call to Echo on the known length receiver the profile
   exactly characterizes safety. The unrestricted binding handles
   the excluded case by raising an exception instead. *)
Theorem cache_mode_iff misses mode k :
  cache_profile misses mode <->
  adequate (Λ:=stack_language (cache_program misses mode)) NotStuck
    (Dispatching 10 [8;2] []) ((tt,k),None) (λ _ _, True).
Proof.
  split.
  - intros Hmode. apply adequate_alt. intros threads σ Hrun.
    have H := cache_safe misses mode 8 2 k Hmode (ex_intro _ (global_plain []) eq_refl)
      (ex_intro _ global_receiver eq_refl).
    split; first done. by apply (proj1 (adequate_alt _ _ _ _) H _ _ Hrun).
  - intros H. destruct misses; last by right. left. intros ->.
    by apply (cache_miss_stuck (tt,k) (λ _ _, True)).
Qed.

Theorem cache_all_inputs misses mode :
  cache_profile misses mode <->
  ∀ f x k, live (integer_heap EchoInstalled) f -> live (integer_heap EchoInstalled) x ->
    adequate (Λ:=stack_language (cache_program misses mode)) NotStuck
      (Dispatching 10 [f;x] []) ((tt,k),None)
      (λ r σ, r = use_reply mode f x EchoInstalled ∧ σ.2 = pending r ∧
        σ.1 = cache_after mode x (tt,k) ∧
        heap_closed (integer_heap EchoInstalled) ∧
        Forall (live (integer_heap EchoInstalled)) [exit_identity r;10;f;x]).
Proof.
  split.
  - intros Hmode f x k Hf Hx. apply adequate_alt. intros threads σ Hrun.
    destruct (proj1 (adequate_alt _ _ _ _) (cache_safe misses mode f x k Hmode Hf Hx)
      _ _ Hrun) as [Hpost Hsafe]. split; last done. intros r rest Hdone.
    destruct (Hpost _ _ Hdone) as (He & Hcall & (_ & Hclosed & Hlive) & _).
    destruct (proj1 (cache_at misses mode Hmode f x (tt,k) _ _) Hcall) as [Hr Ht].
    by split; last split.
  - intros H. apply (cache_mode_iff _ _ 0). apply adequate_alt. intros threads σ Hrun.
    destruct (proj1 (adequate_alt _ _ _ _) (H 8 2 0 (ex_intro _ (global_plain []) eq_refl)
      (ex_intro _ global_receiver eq_refl)) _ _ Hrun) as [_ Hsafe]. by split.
Qed.

Example cache_counts k :
  stack_terminates (cache_program RequireHit CacheHit) (Dispatching 10 [8;2] [])
    ((tt,k),None) (Returned 17) (tt,S k) ∧
  stack_terminates (cache_program RequireHit CacheHit) (Dispatching 10 [7;2] [])
    ((tt,k),None) (Raised 7) (tt,S k) ∧
  stack_terminates (cache_program RequireHit BadSize) (Dispatching 10 [8;2] [])
    ((tt,k),None) (Raised 18) (tt,k).
Proof.
  split; first exact (cache_terminates RequireHit CacheHit ltac:(left; discriminate) 8 2 (tt,k)).
  split; [exact (cache_terminates RequireHit CacheHit ltac:(left; discriminate) 7 2 (tt,k))|
    exact (cache_terminates RequireHit BadSize ltac:(left; discriminate) 8 2 (tt,k))].
Qed.

(* Installing the fallback removes the mode premise. It also ensures
   that a miss at 300 reports the public exception without a hit. *)
Theorem cache_with_fallback mode k :
  adequate (Λ:=stack_language (cache_program DelegateMiss mode)) NotStuck
    (Dispatching 10 [8;2] []) ((tt,k),None)
    (λ r σ, r = length_reply mode ∧ σ.2 = pending r ∧
      σ.1 = cache_after mode 2 (tt,k)).
Proof.
  have Hprofile : cache_profile DelegateMiss mode by right.
  apply adequate_alt. intros threads σ Hrun.
  have H := proj1 (cache_all_inputs _ _) Hprofile 8 2 k
    (ex_intro _ (global_plain []) eq_refl) (ex_intro _ global_receiver eq_refl).
  destruct (proj1 (adequate_alt _ _ _ _) H _ _ Hrun) as [Hpost Hsafe].
  split; last done. intros r rest Hdone.
  destruct (Hpost _ _ Hdone) as (Hr & He & Ht & _).
  split; [by rewrite Hr; destruct mode|done].
Qed.

Example fallback_raises k :
  stack_terminates (cache_program DelegateMiss OutOfMemory) (Dispatching 10 [8;2] [])
    ((tt,k),None) (Raised 19) (tt,k).
Proof. exact (cache_terminates DelegateMiss OutOfMemory ltac:(by right) 8 2 (tt,k)). Qed.
