From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace CodeNames
  Interop NativeExamples NativeStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionMachine
  ExpressionFrame ExpressionBoundary StackProgram SortServices SegmentOperands Flow FlowTyping
  FlowServices FlowOperands FlowControl FlowBody SavedGlobalModel SavedGlobalProgram
  LazyModel LazyService LazyGraph LazySupport.

Section Readiness.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Variable take bit : bool.
  Local Notation api := (lazy_api take bit).
  Local Notation bodies := (lazy_bodies take bit).
  Local Notation roots := (private_roots (lazy_extra γ)).
  Local Notation sites table := (route_services api read_bit table γ lazy_heap roots SharedCalls).
  Local Notation outer := (sites lazy_outer_table).
  Local Notation obj := (@ObjectValue nat).

  Lemma lazy_fetch inputs w :
    segment_summary (Σ:=Σ) api lazy_outer_table γ lazy_heap roots inputs
      [LoadNameLiteral 0;ResolveGlobal] w
      (λ v u, @Returned _ nat v = Returned (obj (selected_target w)) ∧ u = w).
  Proof.
    apply (summary_exact _ _ _ _ _ _ [LoadNameLiteral 0] [obj 12] ResolveGlobal).
    - apply LoadsNext; try done. constructor.
    - done.
    - intros _. apply lazy_target_support.
    - exact (lift_value_at ObjectValue _ _ _ _ (target_at w)).
  Qed.

  (* Only the chosen arm has to retain its service obligations. After
     the first successful test the lookup on the longer path is run
     specifically in EchoInstalled, never in the incoming world. *)
  Lemma lazy_arm inputs :
    outer (select_arm bit (select_arm take other_arm simple_arm)
      (select_arm take simple_arm other_arm)) inputs EchoInstalled.
  Proof.
    have Hpath : select_arm bit (select_arm take other_arm simple_arm)
        (select_arm take simple_arm other_arm) =
        (if Bool.eqb take bit then other_arm else simple_arm) by destruct take,bit.
    rewrite Hpath. destruct (Bool.eqb take bit).
    - eapply require_binding; first apply lazy_fetch.
      intros v t _. apply call_only_services. by repeat split.
    - apply call_only_services. by repeat split.
  Qed.

  Lemma lazy_outer_ready y w :
    outer (lazy_routes take) (body_inputs [2;y]) w.
  Proof.
    unfold lazy_routes. eapply require_binding; first apply lazy_fetch.
    intros first u [[= ->] ->]. eapply require_binding.
    - apply (summary_loaded _ _ _ _ _ _ _ _ (obj 2)).
      apply LoadsNext; try done. constructor.
    - intros arg t [-> ->]. eapply require_binding.
      + apply (summary_loaded _ _ _ _ _ _ _ _ (obj 2)).
        apply LoadsNext; try done. constructor.
      + intros left s [-> ->]. eapply require_decision.
        * apply (summary_call _ _ _ _ _ _ [LoadConstant 0;ReadLocal 0] 3 [2]).
          do 2 (apply LoadsNext; try done). constructor.
        * intros v final (x & -> & Hcall).
          apply (switch_entry take bit w) in Hcall as [H ->].
          have Hbit : x = canonical_bit bit by destruct w; simpl in H; congruence.
          subst x. exists bit. split; [apply read_canonical|apply lazy_arm].
  Qed.

  Lemma lazy_switch_ready w :
    sites (lazy_switch_table bit)
      (BindRoute [ReadLocal 0;LoadNameLiteral 0;LookupAttribute] (ExitRoute [LoadConstant 0]))
      (body_inputs [2]) w.
  Proof.
    eapply require_binding.
    - eapply (summary_exact _ _ _ _ _ _ [ReadLocal 0;LoadNameLiteral 0]
        [obj 2;obj 13] LookupAttribute).
      + do 2 (apply LoadsNext; try done). constructor.
      + done.
      + intros _. apply lazy_switch_support.
      + exact (lift_value_at ObjectValue _ _ _ _ (trigger_at w)).
    - intros v t _. by apply call_only_services.
  Qed.

  Theorem lazy_ready key f xs w :
    lazy_dispatch f xs w = PythonFrame key ->
    flow_ready (Σ:=Σ) binding_api read_bit bodies (flow_participant binding_api read_bit bodies)
      lazy_dispatch (callbacks (W:=binding_state) (reject_call 7))
      key γ lazy_heap (lazy_extra γ) xs w.
  Proof.
    intros H%lazy_shape. destruct key.
    - destruct H as [y ->]. exists (lazy_routes take).
      split; first apply checked_lazy. split; last apply lazy_outer_ready.
      constructor; first by exists (global_plain [16;3]).
      constructor; first by exists (global_plain [4;11]).
      exact (code_table_live _ _ _ _ _ (lazy_closed w) (proj1 (lazy_tables w))).
    - subst xs. exists (BindRoute [ReadLocal 0;LoadNameLiteral 0;LookupAttribute]
        (ExitRoute [LoadConstant 0])). split; first done. split; last apply lazy_switch_ready.
      constructor; first by exists (global_plain [15;17;18]).
      constructor; first by destruct bit; exists (global_plain []).
      exact (code_table_live _ _ _ _ _ (lazy_closed w) (proj2 (lazy_tables w))).
    - destruct H as (x & y & ->). exists (ExitRoute [ReadLocal 1]).
      split; first done. split; last by apply call_only_services.
      constructor; [by exists (global_plain [])|done].
  Qed.
End Readiness.
