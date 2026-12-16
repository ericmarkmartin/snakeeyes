From Stdlib Require Import String.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length Integral Boxing
  Interop CallStack NativeExamples NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame
  ExpressionExact FrameExact ExpressionTransition FrameSteps StackWP StackRuns StackProgram
  SavedGlobalModel BoxedModel BoxedHeap SortExamples SortProgram.

Local Open Scope string_scope.

Definition boxed_operand mode x w :=
  match measure_result mode x w with
  | Returned n => constructed n
  | Raised e => Raised e
  end.

Definition use_reply mode f x w :=
  match boxed_operand mode x w with
  | Returned y => if Nat.eqb f 8 then Returned y else Raised 7
  | Raised e => Raised e
  end.

Section Evaluation.
  Variable mode : length_mode.
  Local Notation api := (use_api mode).
  Local Notation p := (use_program mode).
  Local Notation m := (use_calls mode).

  Lemma boxed_operand_at f x w :
    expression_at api use_table (use_locals f x) (Expr.BoxInteger raw_operand) w
      (tagged_exit ObjectValue (boxed_operand mode x w)) w.
  Proof.
    have Hmeasure : expression_at api use_table (use_locals f x) raw_operand w
      (tagged_exit (λ n, ScalarValue (length_Z n)) (measure_result mode x w)) w.
    { eapply exact_measure with (x := x); [apply exact_local; done|by intros]. }
    unfold boxed_operand. destruct (measure_result mode x w) as [n|e].
    - eapply exact_box with (z := length_Z n); [exact Hmeasure|apply cached_at].
    - by apply operand_error.
  Qed.

  Lemma use_callee_at f y w :
    effect_at (call m f [y]) w (if Nat.eqb f 8 then Returned y else Raised 7) w.
  Proof.
    intros r u. destruct (Nat.eqb_spec f 8) as [->|Hne].
    - rewrite (call_selected m 8 [y] w (NativeEntry Echo) eq_refl). apply native_echo_run.
    - have Hselect : use_select f [y] w = OtherEntry.
      { unfold use_select. case_bool_decide as Hmany; first by destruct Hmany.
        case_bool_decide; naive_solver. }
      by rewrite (call_selected m f [y] w OtherEntry Hselect) native_external_run.
  Qed.

  Theorem use_at f x w :
    effect_at (call m 10 [f;x]) w (use_reply mode f x w) w.
  Proof.
    apply (exact_python use_select (boxed_api mode) use_bodies (callbacks (reject_call 7)) tt);
      [done|by eexists; reflexivity|].
    have Harg := boxed_operand_at f x w. unfold use_reply.
    destruct (boxed_operand mode x w) as [y|e].
    - eapply exact_call with (f := f) (xs := [y]).
      + apply exact_local. done.
      + eapply exact_cons; [exact Harg|apply exact_no_args].
      + apply use_callee_at.
    - eapply argument_error with (f := f); [apply exact_local; done|].
      by apply first_error.
  Qed.

  Theorem use_adequate f x w :
    live (integer_heap w) f -> live (integer_heap w) x ->
    adequate (Λ:=stack_language p) NotStuck (Dispatching 10 [f;x] []) (w,None)
      (λ r σ, r = use_reply mode f x w ∧ σ = (w,pending r) ∧
        heap_closed (integer_heap σ.1) ∧ Forall (live (integer_heap σ.1)) [exit_identity r;10;f;x]).
  Proof.
    intros Hf Hx. apply adequate_alt. intros threads [u err] Hrun.
    destruct (proj1 (adequate_alt _ _ _ _) (use_safe mode f x w Hf Hx)
      _ _ Hrun) as [Hpost Hprogress]. split; last done. intros r rest Hdone.
    destruct (Hpost _ _ Hdone) as (He & Hcall & Hlive).
    apply (use_at f x w) in Hcall as [-> Hu]. cbn [fst snd] in He, Hu. by subst u err.
  Qed.

  Theorem use_terminates f x w :
    stack_terminates p (Dispatching 10 [f;x] []) (w,None) (use_reply mode f x w) w.
  Proof. rewrite call_termination. by apply use_at. Qed.
End Evaluation.

(* The measurement and constructor have separate error identities.
   On a successful construction, the callee can alias the cached
   integer or even be the object that will become pending. *)
Example use_cache : use_reply CacheHit 8 2 EchoInstalled = Returned 17.
Proof. reflexivity. Qed.
Example use_bad_length : use_reply BadSize 8 2 EchoInstalled = Raised 18.
Proof. reflexivity. Qed.
Example use_no_memory : use_reply OutOfMemory 8 2 EchoInstalled = Raised 19.
Proof. reflexivity. Qed.
Example use_alias_callee : use_reply CacheHit 17 2 EchoInstalled = Raised 7.
Proof. reflexivity. Qed.
Example use_alias_error : use_reply CacheHit 7 2 EchoInstalled = Raised 7.
Proof. reflexivity. Qed.

(* These instances discharge the initial graph and ownership conditions
   even when the callee, the argument and the pending exception alias. *)
Example use_verified mode :
  adequate (Λ:=stack_language (use_program mode)) NotStuck
    (Dispatching 10 [8;2] []) (EchoInstalled,None)
    (λ r σ, r = match mode with
                 | CacheHit => Returned 17
                 | BadSize => Raised 18
                 | OutOfMemory => Raised 19
                 end ∧ σ = (EchoInstalled,pending r) ∧
      heap_closed (integer_heap σ.1) ∧ Forall (live (integer_heap σ.1)) [exit_identity r;10;8;2]).
Proof.
  have H := use_adequate mode 8 2 EchoInstalled.
  have Hf : live (integer_heap EchoInstalled) 8 by exists (global_plain []).
  have Hx : live (integer_heap EchoInstalled) 2 by exists global_receiver.
  by specialize (H Hf Hx); destruct mode.
Qed.

Lemma use_failure_verified mode f x w err :
  live (integer_heap w) f -> live (integer_heap w) x ->
  use_reply mode f x w = Raised err ->
  adequate (Λ:=stack_language (use_program mode)) NotStuck
    (Dispatching 10 [f;x] []) (w,None)
    (λ r σ, r = Raised err ∧ σ = (w,Some err) ∧
      heap_closed (integer_heap σ.1) ∧ Forall (live (integer_heap σ.1)) [err;10;f;x]).
Proof.
  intros Hf Hx Hreply. apply adequate_alt. intros threads σ Hrun.
  destruct (proj1 (adequate_alt _ _ _ _) (use_adequate mode f x w Hf Hx)
    _ _ Hrun) as [Hpost Hprogress]. split; last done. intros r rest Hdone.
  destruct (Hpost _ _ Hdone) as [-> [-> Hheap]]. rewrite Hreply in Hheap |- *.
  by split; last split.
Qed.

Example use_alias_error_verified :
  adequate (Λ:=stack_language (use_program CacheHit)) NotStuck
    (Dispatching 10 [7;2] []) (EchoInstalled,None)
    (λ r σ, r = Raised 7 ∧ σ = (EchoInstalled,Some 7) ∧
      heap_closed (integer_heap σ.1) ∧ Forall (live (integer_heap σ.1)) [7;10;7;2]).
Proof.
  apply use_failure_verified; [by exists (global_plain [])|by exists global_receiver|done].
Qed.

Example use_every_alias :
  adequate (Λ:=stack_language (use_program CacheHit)) NotStuck
    (Dispatching 10 [18;18] []) (EchoInstalled,None)
    (λ r σ, r = Raised 18 ∧ σ = (EchoInstalled,Some 18) ∧
      heap_closed (integer_heap σ.1) ∧ Forall (live (integer_heap σ.1)) [18;10;18;18]).
Proof. apply use_failure_verified; [by exists (global_plain [])|by exists (global_plain [])|done]. Qed.
