From Stdlib Require Import Lia ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Integral Boxing Interop.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionMachine
  ExpressionFrame FrameControl FrameProjection SortServices SortProjection SortMatch
  SavedGlobalModel BoxedModel SortExamples SortProgram SortOutcomes CacheMachine.

Definition counter_step (v t : cache_state) := v.2 ≤ t.2.

Section Cache.
  Variable misses : miss_policy.
  Variable mode : length_mode.
  Variable f x : nat.
  Local Notation inputs := (body_inputs [f;x]).
  Local Notation high := (use_api mode).
  Local Notation low := (cache_api misses mode).
  Local Notation action api := (instruction_effect api use_table inputs).
  Local Notation site := (site_projects cache_view (λ _, True) counter_step
    high low use_table inputs SharedCalls).
  Local Notation tagged := (tagged_exit (λ n, ScalarValue (Id:=nat) (length_Z n))).
  Local Notation saved := ([ObjectValue f]).
  Local Notation target := (ObjectValue x :: saved).

  Lemma measured_here v :
    effect_at (action low MeasureLength target) v
      (tagged (measure_result mode x EchoInstalled)) v.
  Proof. apply lift_value_at. by intros. Qed.

  Lemma measured_site : site MeasureLength target.
  Proof.
    apply site_at. intros v _. exists (tagged (measure_result mode x EchoInstalled)), v.
    split; first by apply lift_value_at; intros.
    split; first apply measured_here. split; first done. intros _. apply le_n.
  Qed.

  Lemma cached_here n v :
    cache_supported misses n ->
    effect_at (action low MakeInteger (ScalarValue (length_Z n) :: saved)) v
      (tagged_exit ObjectValue (constructed n)) (cache_advance n v).
  Proof. intros H. exact (lift_value_at ObjectValue _ _ _ _ (cache_read_at misses n v H)). Qed.

  Lemma cached_site n :
    cache_supported misses n -> site MakeInteger (ScalarValue (length_Z n) :: saved).
  Proof.
    intros H. apply site_at. intros v _.
    exists (tagged_exit ObjectValue (constructed n)), (cache_advance n v).
    split; first exact (lift_value_at ObjectValue _ _ _ _ (cached_at n EchoInstalled)).
    split; first by apply cached_here. split; first done. intros _.
    unfold cache_advance. destruct (Z.eqb _ _); [apply Nat.le_succ_diag_r|apply le_n].
  Qed.

  Lemma cached_request y : site (InvokeObject 1) [ObjectValue y;ObjectValue f].
  Proof.
    apply (site_request _ _ _ _ _ _ _ f [y] []). intros v out t _ Hcall.
    apply cache_call_at in Hcall as [-> ->]. split; last done.
    apply use_callee_at. done.
  Qed.

  Theorem cache_projects v :
    cache_profile misses mode ->
    projects_code cache_view (λ _, True) counter_step
      high low use_table inputs SharedCalls [] use_code v.
  Proof.
    intros Hmode. eapply project_local with (x := ObjectValue f); first done.
    eapply project_local with (x := ObjectValue x); first done.
    eapply project_head; [apply measured_site|apply measured_here|].
    destruct (measure_result mode x EchoInstalled) as [n|e] eqn:Hmeasure; last done.
    have H := cache_supported_measure misses mode x n Hmode Hmeasure.
    eapply project_head; [exact (cached_site n H)|exact (cached_here n v H)|].
    destruct (constructed n) as [y|e]; last done.
    split; [apply cached_request|done].
  Qed.

  (* There is a public outcome on a cache miss. The narrower binding
     has no successor, so a proof covering all operands is impossible. *)
  Lemma cache_not_total :
    misses = RequireHit -> ¬ site MakeInteger (ScalarValue 300 :: saved).
  Proof.
    intros -> H. destruct (proj1 (H (tt,0) I)) as (r & t & Hrun).
    - exists (Raised 19), EchoInstalled. apply (lift_value_at ObjectValue _ _ _ _
        (cached_at uncached_value EchoInstalled)). done.
    - by apply lift_value_exact in Hrun as (? & Hbad & _).
  Qed.

End Cache.

Corollary cache_not_projection mode :
  ¬ frame_projection cache_view (λ _, True) counter_step (use_api mode) (cache_api RequireHit mode).
Proof.
  intros H. apply (cache_not_total RequireHit mode 8 2 eq_refl). by apply (ordinary_projection _ _ _ _ _ H).
Qed.
