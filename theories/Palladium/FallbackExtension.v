From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack Participants.
From SnakeEyes.Palladium Require Import ParticipantExtension RetryProjection FallbackControl.

(* The error-release relation lifts independently of both calls.
   The two calls can change private state. A release with hidden
   effects would need its own realization or a different participant. *)
Theorem extension_fallback {W S Id E L : Type}
    (choose : W -> L -> list Id -> Id * option Id)
    (extended : W * S -> L -> list Id -> Id * option Id)
    (matches : E -> bool) (release : E -> W -> W -> Prop) :
  (∀ v k raw, extended v k raw = choose v.1 k raw) ->
  participant_extension fst same_private (fallback_service choose matches release)
    (fallback_service extended matches (extend_release release)).
Proof.
  intros Heq. constructor; try done.
  intros c [w i] e op [u j]. cbn [move fallback_service fst].
  unfold same_private. cbn [snd]. split.
  - inversion 1 as [| |a b d g raw err next Htarget [Hclear Hsame]|]; subst; split; try done.
    + rewrite Heq. constructor.
    + by apply DeliverStep.
    + eapply DiscardStep; eassumption.
    + constructor.
  - intros [H ->]. inversion H as [| |a b d g raw err next Htarget Hclear|]; subst.
    + have Hcmd : extended (u,i) key raw = choose u key raw by apply Heq.
      rewrite -Hcmd. constructor.
    + by apply DeliverStep.
    + eapply DiscardStep; [exact Htarget|by split].
    + constructor.
Qed.
