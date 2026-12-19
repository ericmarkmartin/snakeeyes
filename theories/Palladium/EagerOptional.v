From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Text Interop.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame GetattrGuard GetattrOptional
  CallAgreement SavedGlobalModel GetterHeap DoubleRead EagerProgram EagerPaths EagerDispatch EagerSchedule
  EagerResults.

Import Eager.

Definition eager_optimized kind :=
  OptionalAttr.specialize access_strings known_attr (eager_view kind) (lookup kind).

(* The frame still evaluates the two callable operands and the key.
   When the third argument itself runs getattr, its failures are
   propagated before the outer invocation becomes eligible. *)
Lemma eager_both kind read x n make w r t :
  frame_execution (bodies Reads.Both) (eager_optimized kind) [read;x;n;make] w r t <->
  frame_execution (bodies Reads.Both) (eager_checked kind) [read;x;n;make] w r t.
Proof.
  exact (call_frame_iff (eager_checked kind)
    (OptionalAttr.dispatch access_strings known_attr (eager_view kind) (lookup kind))
    (OptionalAttr.same_pair_guard _ _ _ _ _ (eager_evidence kind))
    (bodies Reads.Both) [read;x;n;make] w r t).
Qed.

Theorem eager_optimized_result kind read x n make :
  implements (frame_execution (bodies Reads.Both) (eager_optimized kind) [read;x;n;make])
    (Schedule.public kind read x n make).
Proof.
  intros w r t. rewrite eager_both. apply eager_result.
Qed.

(* Both callables identify getattr. Use the slot directly at both
   sites, and filter only the second result. *)
Definition eager_fields kind x n :=
  chain (pair kind x 6) (OptionalAttr.filtered (eager_view kind) (lookup kind) x n).

Theorem eager_fields_exact kind x n w r t :
  (∀ d u, pair kind x 6 w (Returned d) u -> is_Some (payload access_strings u n)) ->
  (frame_execution (bodies Reads.Both) (eager_optimized kind) [10;x;n;10] w r t <->
    eager_fields kind x n w r t).
Proof.
  intros Hname. rewrite eager_both -eager_guarded eager_summary.
  apply (OptionalAttr.after_success _ _ _ _ _ (eager_evidence kind)
    (calls kind 10 [x;6]) (pair kind x 6) 10 x n w r t).
  - intros. apply eager_getattr.
  - intros d u Hrun. split; [done|by eapply Hname].
Qed.

Example eager_first_error :
  effect_at (eager_fields Absent 2 6) (Installed true) (Raised 15) Replaced.
Proof.
  intros r t. rewrite -(eager_fields_exact Absent 2 6 (Installed true) r t
    ltac:(intros; by exists read_key)).
  exact (eager_optimized_result Absent 10 2 6 10 (Installed true) r t).
Qed.

Example eager_keeps_default :
  effect_at (eager_fields Absent 2 12) (Installed false) (Returned 14) Replaced.
Proof.
  intros r t. rewrite -(eager_fields_exact Absent 2 12 (Installed false) r t
    ltac:(intros; by exists target_key)).
  exact (eager_optimized_result Absent 10 2 12 10 (Installed false) r t).
Qed.
