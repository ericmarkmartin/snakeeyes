From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Indexed Length.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram ArrayCapacity ArrayDrain ArrayProgram.
Import ListNotations.
Local Open Scope nat_scope.
From SnakeEyes.Runtime Require Import LengthHint Collections SequenceIterator ArrayTrace ArrayWorker ArrayResize.
From SnakeEyes.Runtime Require Import HintProgram HintExample ArrayShape.
From SnakeEyes.Runtime Require Import EffectTrace HintTrace ArrayDrainExample.
From SnakeEyes.Runtime Require Import ArrayClient.
From SnakeEyes.Runtime Require Import ArrayEnd EffectInvariant ArrayInvariant.

(* Explicitly discard the current snapshot before invoking the source
   again. Discarding its slots cannot restore any consumed input. *)
Definition discard w := World (input w) None (retained w) (events w).
Definition discard_current x w :=
  match output w with
  | Some (y,_) => match decide (x = y) with left _ => discard w | right _ => w end
  | None => w
  end.

Lemma discarded x w xs : output w = Some (x,xs) -> discard_current x w = discard w.
Proof. intros Hout. rewrite /discard_current Hout. by destruct (decide (x = x)). Qed.

Definition exhausted_source := discard packed_result.
Definition empty_result := World [] (Some (Target,[])) []
  (Finished Target 0 :: Exhaust :: Start ListPayload 0 :: events packed_result).

Lemma dispose w x xs :
  output w = Some (x,xs) ->
  kept w = xs ++ kept (discard w) /\ input (discard w) = input w.
Proof. intros Hout. by rewrite /kept Hout. Qed.

Lemma second_list :
  effect_at (collect_iterator (ArrayClient.protocol Available zero) ListPayload Source)
    exhausted_source (Returned Target) empty_result.
Proof.
  apply (SequenceIterator.list_success _ _ _ Target exhausted_source); first by intros.
  apply (converted_list get dynamic (hint zero) defaults ArrayClient.allocate
    (lists Available) (tuples Available) Source Target exhausted_source Iterator
    exhausted_source zero exhausted_source (Returned tt) empty_result empty_result).
  - by intros.
  - apply estimate_at.
  - exact (execute_ok (list_program Available Target) Iterator tt 1 zero exhausted_source
      (Returned tt) empty_result eq_refl).
  - by intros.
Qed.

Example visible :
  observe TuplePayload packed_result Value = Some sample /\
  observe TuplePayload exhausted_source Value = None /\
  observe ListPayload empty_result Target = Some [] /\ kept empty_result = [].
Proof. vm_compute. repeat split; reflexivity. Qed.
