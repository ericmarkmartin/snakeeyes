From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack Participants.
From SnakeEyes.Palladium Require Import TailService ParticipantExtension.

(* Forwarding prepares its request from the public world. The private
   state may change during the nested call. On resume the participant
   passes on the result in exactly that new state. *)
Theorem extension_tail {W S Id E Label : Type}
    (plan : W -> Label -> list Id -> tail_decision Id E)
    (extended : W * S -> Label -> list Id -> tail_decision Id E) :
  (∀ v k xs, extended v k xs = plan v.1 k xs) ->
  participant_extension fst same_private (tail_service plan) (tail_service extended).
Proof.
  intros Heq. constructor; try done.
  intros c [w i] e op [u j]. cbn [move tail_service fst].
  unfold same_private. cbn [snd]. split.
  - inversion 1; subst; split; try done.
    + rewrite Heq. constructor.
    + constructor.
  - intros [H ->]. inversion H; subst u; subst.
    + have Hcmd : extended (w,i) label args = plan w label args by apply Heq.
      rewrite -Hcmd. constructor.
    + constructor.
Qed.
