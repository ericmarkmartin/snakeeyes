From Stdlib Require Import PeanoNat.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack Errors Interop CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  Block ManagerStack DirectManagers CatchDecision StoredSelect StoredExecution StoredRelease
  GetterHeap GetterProgram OperandProgram OperandLayout OperandProjected OperandReentry.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  OperandHistory OperandProjection OperandPairHistory.

Local Open Scope nat_scope.
Local Notation world := ((access_state * list nat) * state)%type.

(* This straight-line block has no context manager or except clause.
   Instantiate the general suite theorem with an unused manager
   protocol and the example's single failure identity 7. *)
Local Definition failures (s : handler_stack nat) : exception_view world nat nat := {|
  instance := id;
  instance_of := λ (_ : world) x, if bool_decide (x = 7) then Some x else None;
  class_of := λ _ _,0;
  class_valid := λ _ x, x = 0;
  instance_sound := ltac:(intros v x y; cbn beta; case_bool_decide;
    [intros Heq; injection Heq as ->; done|done]);
  subclass := λ _ x y, Nat.eqb x y;
  subclass_refl := λ _ x _,Nat.eqb_refl x;
  group_items := λ _ _,None;
  traceback := λ _ _,None;
  handled := λ _,visible_handler s;
  none_object := 15
|}.
Local Definition simple_policy s :=
  CatchPolicy (failures s) (λ _ x, Nat.eqb x 0) (λ _ x, Nat.eqb_eq x 0)
    (λ _ _ v e t, e = 7 ∧ t = v).

(* A release can reinstall the failing descriptor in the public
   graph. The modeled callback itself needs no native operations. *)
Definition release_operand (pins : list nat) : release_action world nat :=
  λ dropped err v t, restore_getter pins dropped err (erase v) (erase t) ∧
    t.1.2 = v.1.2 ∧ t.2 = v.2.

Lemma retained_operand pins : silent_for pins (release_operand pins).
Proof.
  intros dropped e [[w log] σ] Hcov [[u next] τ].
  unfold release_operand. rewrite (restore_quiet pins dropped e _ Hcov).
  unfold erase. cbn [fst snd]. naive_solver.
Qed.

Section Selection.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (compiled_operands ptr syms).
  Local Notation m := (stack_semantics p).
  Local Definition manager s := stack_context (λ _,p) s
    (declining_managers (λ v : world, access_heap (erase v)) 15 7 (λ _ _,0)).
  Local Notation low := (operand_binding ptr syms).
  Local Notation source := (mixed_sample ptr syms).

  Definition compact_pair pins abort := block_releases (request_api low)
    active_sample twice discard_both (release_operand pins) (sample_args abort).

  Theorem pair_selection pins abort v plan mode post :
    installed syms v -> with_pins pins abort (erase v) = Some plan ->
    (evaluate_block source mode twice (sample_args abort) v post <->
      plan_observation twice discard_both (sample_args abort) (request_api low)
        active_sample (release_operand pins) no_bits plan mode v post).
  Proof.
    intros Hv Hpick.
    exact (projected_twice low erase (installed syms) (project_operands ptr syms)
      active_sample manager simple_policy v pins abort _ plan mode post Hv Hpick
      (retained_operand pins)).
  Qed.

  (* The same bound on native stack space suffices for the compact
     execution. Preserve the exact log and the status of both calls. *)
  Theorem pair_selected abort w log σ :
    linked syms σ -> capacity σ (operand_capacity abort w) ->
    ∃ slots τ, compact_pair (twice_needs abort w) abort ((w,log),σ)
      (slots,twice_result abort w) ((Replaced,twice_log abort w log),τ) ∧ preserved σ τ.
  Proof.
    intros Hlink Hroom.
    have H := paired_returns ptr syms abort w log σ Hlink Hroom.
    apply (pair_selection _ abort ((w,log),σ) _ _ _ Hlink (proj1 (twice_minimum abort w))) in H.
    change (∃ out t, compact_pair (twice_needs abort w) abort ((w,log),σ) out t ∧
      report_pair abort w log σ (tagged_exit ObjectValue out.2) t) in H.
    destruct H as ([ys r] & [u τ] & Hrun & Heq & Hu & Hp). cbn [fst snd] in *.
    have Hr : r = twice_result abort w.
    { destruct r, (twice_result abort w); try discriminate; by injection Heq as ->. }
    subst u r. by exists ys,τ.
  Qed.
End Selection.
