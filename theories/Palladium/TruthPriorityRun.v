From Stdlib Require Import ZArith Lia.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Truth.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Examples MethodExamples MethodEffect
  MethodAppend MeasuredUpdate Decision DecisionTrace TruthSequence TruthSafety SeparateTruth
  TruthPriority.

(* The test has an inherited stored count. The ordinary length method
   is chosen independently and can run arbitrary code after the test. *)
Lemma inherited_count {Id} `{Countable Id} limit (fault : Id) table x w hd family items :
  effective_slot (truth_world table w) x = Some StoredLength ->
  payloads (storage w) !! x = Some (hd,Published family items) ->
  (Z.of_nat (length items) <= limit)%Z ->
  ∀ r after, separate_question limit fault table tt x w r after <->
    r = Returned (negb (Z.eqb (length items) 0)) ∧ after = w.
Proof.
  intros Hslot Hrow Hlimit r after.
  rewrite separate_answer /fallback Hslot /slot_result.
  have Hlookup : payloads (storage (truth_world table w)) !! x =
      Some (hd,Published family items) by exact Hrow.
  rewrite Hlookup /checked_length. destruct (decide _); [done|lia].
Qed.

Definition inherited_truth limit := separate_question limit 5 {[2 := StoredLength]}.
Definition guarded_methods := replace_override 7 TryAppendSelf 7.
Definition guarded_model limit :=
  effectful_methods (sequence_model limit 5) 5 guarded_methods.
Definition empty_before :=
  alias_start (objects (clear_payload before_method 3 receiver_header)) 3 receiver_header
    ListPayload [] {[2 := Override 7]}.

Section Dispatch.
  Variable limit : Z.
  Local Notation active := (guarded_model limit).
  Local Notation ask := (inherited_truth limit).

  Definition guarded_run w out after :=
    decision_run active ask (enter [3] [] guarded_length) (w,None)
      2 out (after,pending_error out).

  Theorem skip_size (Hlimit : (0 <= limit)%Z) out after :
    guarded_run empty_before out after <-> out = Returned 0%Z ∧ after = empty_before.
  Proof.
    rewrite /guarded_run (guarded_known active ask 3 empty_before false empty_before).
    - by split; [intros [_ H]|intros H; split].
    - exact (inherited_count limit 5 {[2 := StoredLength]} 3 empty_before
        receiver_header ListPayload [] eq_refl eq_refl Hlimit).
  Qed.

  Theorem call_size (Hlimit : (2 <= limit)%Z) out after :
    guarded_run before_method out after <-> measure_returned active 3 before_method out after.
  Proof.
    rewrite /guarded_run (guarded_known active ask 3 before_method true before_method).
    - by split; [intros [_ H]|intros H; split].
    - exact (inherited_count limit 5 {[2 := StoredLength]} 3 before_method
        receiver_header ListPayload receiver_items eq_refl eq_refl Hlimit).
  Qed.

  Theorem guarded_outcomes (Hlimit : (7 <= limit)%Z) out after :
    guarded_run before_method out after <->
    (out = Returned 7%Z ∧ after = after_method) ∨ (out = Raised 5 ∧ after = before_method).
  Proof.
    rewrite (call_size ltac:(lia)).
    have Hstep := method_dispatch (sequence_model limit 5) 5 guarded_methods (Override 7)
      TryAppendSelf 7 3 before_method.
    have Hsuccess : length_result (method_result limit 5 7 (Returned tt)) = Returned 7%Z.
    { exact (checked_value limit 5 7 Hlimit). }
    split.
    - intros (n & Ha & ->). apply (Hstep _ _ eq_refl eq_refl)
        in Ha as (r & (hd & items & Hrow & Hact) & ->).
      have Hstart : payloads (storage before_method) !! 3 =
          Some (receiver_header,Published ListPayload receiver_items) by done.
      rewrite Hstart in Hrow. injection Hrow as <- <-.
      destruct Hact as [[-> ->]|[-> ->]]; [by left|by right].
    - intros [[-> ->]|[-> ->]].
      + exists (method_result limit 5 7 (Returned tt)). split; last done.
        apply (Hstep _ _ eq_refl eq_refl). exists (Returned tt). split; last done.
        exists receiver_header, receiver_items. split; first done. by left.
      + exists (Raised 5). split; last done. apply (Hstep _ _ eq_refl eq_refl).
        exists (Raised 5). split; last done. exists receiver_header, receiver_items.
        split; first done. by right.
  Qed.
End Dispatch.
