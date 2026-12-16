From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Palladium Require Import StatementSlots StatementTrace StatementAssign.

Section Trace.
  Context {W Id A E : Type}.
  Variable place : LocalStore.site.
  Variable rhs : list Id -> effect W Id E.
  Variable body : local_effect W Id A E.
  Variable xs : list Id.
  Local Notation action := (assign_effect place rhs body xs).

  Lemma assignment_failed w e u :
    effect_at (rhs xs) w (Raised e) u ->
    transition_at action w (xs,Raised e) u.
  Proof.
    intros He r t. split.
    - intros (ans & mid & Hr & Hrest). by apply He in Hr as [-> ->].
    - intros Hrest. exists (Raised e),u. split; last done. by apply He.
  Qed.

  Lemma assignment_completed w v u out t :
    effect_at (rhs xs) w (Returned v) u ->
    transition_at (body (LocalStore.values place v xs)) u out t ->
    transition_at action w (LocalStore.leave place out) t.
  Proof.
    intros Hv Hb r after. split.
    - intros (ans & mid & Hr & Hrest). apply Hv in Hr as [-> ->].
      destruct Hrest as (current & Hwork & ->). by apply Hb in Hwork as [-> ->].
    - intros [-> ->]. exists (Returned v),u. split; first by apply Hv.
      exists out. split; last done. by apply Hb.
  Qed.
End Trace.
