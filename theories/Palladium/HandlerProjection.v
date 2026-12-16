From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop ExceptionStack.
From SnakeEyes.Palladium Require Import FrameProjection HandlerControl.

Section Calls.
  Context {W Id Frame Native : Type}.
  Variable m : handler_stack Id -> call_semantics W Id Id Frame Native.

  (* Reduce a known first action. Preserve all outcomes of the handler,
     including replacement exceptions and changes to the world. *)
  Lemma handled_after s f xs handle w r u :
    effect_at (call (m s) f xs) w r u ->
    ∀ out after, handled_call m s f xs handle w out after <->
      match r with
      | Returned x => out = Returned x ∧ after = u
      | Raised e => call (m (push_frame (Some e) s)) handle [e] u out after
      end.
  Proof.
    intros Hrun out after. split.
    - intros [(x & -> & Hfirst)|(e & mid & Hfirst & Hnext)];
        apply Hrun in Hfirst as [<- <-]; done.
    - destruct r as [x|e].
      + intros [-> ->]. left. exists x. split; first done. by apply Hrun.
      + intros Hnext. right. exists e,u. split; last done. by apply Hrun.
  Qed.

  Lemma handled_congr (m' : handler_stack Id -> call_semantics W Id Id Frame Native) :
    (∀ t f xs w r u, call (m t) f xs w r u <-> call (m' t) f xs w r u) ->
    ∀ s f xs handle w r u, handled_call m s f xs handle w r u <->
      handled_call m' s f xs handle w r u.
  Proof.
    intros H s f xs handle w r u. split.
    all: intros [(x & -> & Hfirst)|(e & mid & Hfirst & Hnext)].
    all: try (left; exists x; split; [done|by apply H]).
    all: right; exists e,mid; split; by apply H.
  Qed.

  Context {V Frame' Native' : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable actual : handler_stack Id -> call_semantics V Id Id Frame' Native'.

  (* The same private-state invariant must be available at the
     exceptional boundary, before executing the handler. *)
  Lemma projects_handler :
    (∀ t, projects_calls view valid (call (m t)) (call (actual t))) ->
    ∀ s handle, projects_calls view valid
      (λ f xs, handled_call m s f xs handle)
      (λ f xs, handled_call actual s f xs handle).
  Proof.
    intros Hproject s handle f xs v r t Hrun Hv.
    destruct Hrun as [(x & -> & Hfirst)|(e & mid & Hfirst & Hnext)].
    - destruct (Hproject _ _ _ _ _ _ Hfirst Hv) as [Hcall Ht].
      split; last done. left. by exists x.
    - destruct (Hproject _ _ _ _ _ _ Hfirst Hv) as [Hcall Hmid].
      destruct (Hproject _ _ _ _ _ _ Hnext Hmid) as [Hlast Ht].
      split; last done. right. by exists e,(view mid).
  Qed.
End Calls.
