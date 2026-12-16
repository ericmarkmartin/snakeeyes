From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects Block
  StoredForward HeldCalls HeldLower HeldForecast HeldSource
  GetterHeap OperandProgram OperandOutcome.

Local Open Scope nat_scope.

Module EchoPlan.
  Definition rules : Forwarding.rules (Id:=nat) :=
    <[(8,1):=Forwarding.Argument 0]>∅.
  Definition summary := result_position rules.

  Lemma rule_valid : Forwarding.runtime_fact rules operand_effective.
  Proof.
    intros f xs w x t Hr. unfold rules.
    destruct (decide ((f,length xs) = (8,1))) as [He|Hne].
    - rewrite He lookup_insert. destruct xs as [|u [|v more]]; try discriminate.
      injection He as ->. by apply (operand_echo u w) in Hr as [[= ->] _].
    - by rewrite lookup_insert_ne // lookup_empty.
  Qed.

  Lemma checked : CallPlan.faithful summary operand_calls (λ _,True).
  Proof. exact (forwarding_forecast rules operand_effective rule_valid). Qed.

  (* The original input use is overwritten and the next callee is
     exactly the first result. Prediction does not remove either call. *)
  Definition value (self : bool) := if self then 8 else 2.
  Definition args self := [8;value self].
  Definition calls self : list (Held.request nat) :=
    [(8,[value self]);(value self,[value self])].
  Definition result (self : bool) : api_result nat nat :=
    if self then Returned 8 else Raised 7.
  Definition locals (self : bool) : list nat := if self then [8;8] else [2].

  Lemma prepared self :
    CallPlan.prepare summary Masked.source (args self) = Some (value self,calls self).
  Proof. by destruct self. Qed.

  Lemma second self w :
    effect_at (operand_calls (value self) [value self]) w (result self) w.
  Proof. destruct self; [apply operand_echo|apply Masked.invalid_call]. Qed.

  Theorem observed self mode w post :
    evaluate_block operand_effective mode Masked.source (args self) w post <->
    post (tagged_exit ObjectValue (result self)) w.
  Proof.
    rewrite (CallPlan.specialized operand_effective _ _ _ _ checked _ _ _ _ w I (prepared self)).
    cbn [calls CallPlan.observe].
    rewrite (observe_at _ _ _ _ _ _ _ (operand_echo (value self) w)) /dispatch_exit
      (observe_at _ _ _ _ _ _ _ (second self w)).
    by destruct self.
  Qed.

  Lemma retained self w out t :
    Held.execute operand_calls (value self) (calls self) [] w out t <->
    out = (locals self,result self) ∧ t = w.
  Proof.
    cbn [calls Held.execute]. split.
    - intros (r & u & Hfirst & Hnext).
      apply (operand_echo _ w) in Hfirst as [-> ->].
      destruct Hnext as (s & v & Hsecond & Htail).
      apply (second self w) in Hsecond as [-> ->]. by destruct self.
    - intros [-> ->]. exists (Returned (value self)),w.
      split; first by apply operand_echo.
      exists (result self),w. split; first by apply second. by destruct self.
  Qed.

  Lemma bad_index self :
    CallPlan.prepare (λ _ _, Some 1) Masked.source (args self) = None.
  Proof. by destruct self. Qed.

  (* A summary for pick cannot predict either argument throughout
     the lifetime of the program. Its object identity does not fix
     its implementation. *)
  Lemma mutable_picker rule :
    CallPlan.faithful rule operand_calls (λ _,True) ->
    CallPlan.learned rule (22,[13;2]) = None.
  Proof.
    intros H.
    have Hbefore : operand_calls 22 [13;2] (Installed false) (Returned 2) (Installed false)
      by apply operand_choose.
    have Hafter : operand_calls 22 [13;2] Replaced (Returned 13) Replaced
      by apply operand_choose.
    destruct (CallPlan.learned rule (22,[13;2])) as [z|] eqn:Hz; last done.
    have H2 := proj2 (H _ _ _ _ _ I Hbefore) _ Hz.
    have H13 := proj2 (H _ _ _ _ _ I Hafter) _ Hz.
    congruence.
  Qed.
End EchoPlan.
