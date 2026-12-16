From Stdlib Require Import String ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length Integral Boxing
  Interop NativeExamples NativeStack NativeStackRuns CallStack CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame FrameControl FrameSteps FrameProjection StackProgram
  SavedGlobalModel BoxedModel BoxedHeap SortExamples SortProgram SortOutcomes.

(* A partial binding for the already checked use_body. The public
   world is fixed at EchoInstalled. Internally the binding counts
   cache accesses, including a hit whose subsequent call fails. *)
Definition cache_state := (unit * nat)%type.
Definition cache_view (_ : cache_state) := EchoInstalled.
Definition cache_next (v : cache_state) : cache_state := (tt,S v.2).
Definition cache_measure mode x : effect cache_state (length_value 1000) nat :=
  λ v r t, r = measure_result mode x EchoInstalled ∧ t = v.
Inductive miss_policy := RequireHit | DelegateMiss.
Definition cache_lookup misses (z : Z) : effect cache_state nat nat :=
  if Z.eqb z 7 then λ v r t, r = Returned 17 ∧ t = cache_next v
  else match misses with
       | RequireHit => impossible_effect
       | DelegateMiss => λ v r t,
           box_integer cached_ints z EchoInstalled r EchoInstalled ∧ t = v
       end.
Definition cache_advance (n : length_value 1000) v :=
  if Z.eqb (length_Z n) 7 then cache_next v else v.

(* No global or attribute service. The smaller variant can only
   box the cached value. The other delegates a miss to the public
   integer constructor, preserving allocation failures. *)
Definition cache_base misses mode :=
  ExpressionRuntime (λ _, impossible_effect) (λ _ _, impossible_effect)
    (λ _ _, impossible_effect) 1000%Z (cache_measure mode) (cache_lookup misses).
Definition cache_select (f : nat) (xs : list nat) (_ : cache_state) :=
  use_select f xs EchoInstalled.
Definition cache_program misses mode := stack_program cache_select (cache_base misses mode) use_bodies 7.
Definition cache_calls misses mode := stack_semantics (cache_program misses mode).
Definition cache_api misses mode := replace_calls (cache_base misses mode) (call (cache_calls misses mode)).
Definition cache_heap (v : cache_state) := integer_heap (cache_view v).
Definition cache_after mode x (v : cache_state) :=
  match measure_result mode x EchoInstalled with
  | Returned n => cache_advance n v
  | Raised _ => v
  end.

(* The particular frame is used for any two argument identities. A
   profile can therefore rely on the mode, but not on a specific alias. *)
Definition cache_profile (misses : miss_policy) mode := mode ≠ OutOfMemory ∨ misses = DelegateMiss.
Definition cache_supported misses (n : length_value 1000) :=
  Z.eqb (length_Z n) 7 = true ∨ misses = DelegateMiss.

Lemma cache_supported_measure misses mode x n :
  cache_profile misses mode -> measure_result mode x EchoInstalled = Returned n ->
  cache_supported misses n.
Proof.
  intros [Hmode|Hm] Hsize; last by right. left.
  by destruct x as [|[|[|x]]], mode; try discriminate; try injection Hsize as <-.
Qed.

Lemma cache_call_at misses mode f y v :
  effect_at (call (cache_calls misses mode) f [y]) v
    (if Nat.eqb f 8 then Returned y else Raised 7) v.
Proof.
  intros r u. destruct (Nat.eqb_spec f 8) as [->|Hne].
  - rewrite (call_selected (cache_calls misses mode) 8 [y] v (NativeEntry Echo) eq_refl).
    apply native_echo_run.
  - have Hselect : cache_select f [y] v = OtherEntry.
    { unfold cache_select, use_select. case_bool_decide as Hmany; first by destruct Hmany.
      case_bool_decide; naive_solver. }
    by rewrite (call_selected (cache_calls misses mode) f [y] v OtherEntry Hselect) native_external_run.
Qed.

Lemma cache_read_at misses n v :
  cache_supported misses n ->
  effect_at (cache_lookup misses (length_Z n)) v (constructed n) (cache_advance n v).
Proof.
  rewrite /cache_supported /cache_lookup /cache_advance /constructed.
  destruct (Z.eqb (length_Z n) 7) eqn:Hhit; first done.
  intros [H | ->] r t; first done. split.
  - intros [H ->]. apply (cached_at n EchoInstalled) in H as [-> _].
    by rewrite /constructed Hhit.
  - intros [-> ->]. split; last done. apply (cached_at n EchoInstalled).
    by rewrite /constructed Hhit.
Qed.
