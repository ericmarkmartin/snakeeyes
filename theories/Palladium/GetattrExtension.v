From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack Participants.
From SnakeEyes.Palladium Require Import ParticipantExtension RetryProjection GetattrService.

Definition extend_arity {W S Id E} (arity : list Id -> W -> E -> W -> Prop)
    raw (v : W * S) e (t : W * S) := arity raw v.1 e t.1 ∧ t.2 = v.2.

(* The lookup can change the private implementation state. The service
   itself, including its rejection and clearing transitions here, acts
   only on the public world. *)
Theorem extension_getattr {W S Id E : Type}
    (reader : W -> Id) (missing : E -> bool)
    (clear : E -> W -> W -> Prop) (arity : list Id -> W -> E -> W -> Prop) :
  participant_extension (fst (B:=S)) same_private
    (AttrService.service reader missing clear arity)
    (AttrService.service (λ v, reader v.1) missing (extend_release clear) (extend_arity arity)).
Proof.
  constructor; try done. intros c [w i] e op [u j]. cbn [move AttrService.service fst].
  unfold same_private. cbn [snd]. split.
  - inversion 1 as [|a b d t Hbad [Herr Hsame]| |a b c' d err t Hmatch [Hrelease Hsame]];
      subst; split; try done.
    + by eapply AttrService.Begin.
    + by apply AttrService.Invalid.
    + by apply AttrService.Forward.
    + by eapply AttrService.UseDefault.
  - intros [H ->]. inversion H as [raw init x n d Hargs|a b d t Hbad Herr| |a b c' d err t Hmatch Hrelease]; subst.
    + exact (AttrService.Begin (λ v : W * S, reader v.1) missing (extend_release clear)
        (extend_arity arity) _ _ _ _ _ Hargs).
    + apply AttrService.Invalid; [done|by split].
    + by apply AttrService.Forward.
    + eapply AttrService.UseDefault; [exact Hmatch|by split].
Qed.
