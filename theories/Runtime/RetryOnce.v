From Stdlib Require Import ssreflect.
From stdpp Require Import tactics.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.

(* The handler consumes the current exception. Both the failing
   operation and cleanup can change the world, so the next invocation
   starts after both transitions. A failure of that invocation escapes. *)
Section Retry.
  Context {W A E : Type}.
  Variable attempt : effect W A E.
  Variable clear : E -> W -> W -> Prop.

  Definition recovered_state before fresh :=
    ∃ e mid, attempt before (Raised e) mid ∧ clear e mid fresh.

  Definition retry_once : effect W A E :=
    λ w out after,
      (∃ y, out = Returned y ∧ attempt w out after) ∨
      (∃ fresh, recovered_state w fresh ∧ attempt fresh out after).

  Lemma retry_returned w y after :
    retry_once w (Returned y) after <->
    attempt w (Returned y) after ∨
      ∃ fresh, recovered_state w fresh ∧ attempt fresh (Returned y) after.
  Proof. rewrite /retry_once. naive_solver. Qed.

  Lemma retry_raised w e after :
    retry_once w (Raised e) after <->
    ∃ fresh, recovered_state w fresh ∧ attempt fresh (Raised e) after.
  Proof. rewrite /retry_once. naive_solver. Qed.

  (* A single-attempt contract remains valid when the recovery states
     all reestablish it. A separate existence condition is needed in
     the reverse direction for any particular failure. *)
  Theorem retry_refines w :
    (∀ fresh, recovered_state w fresh -> ∀ out after,
      attempt fresh out after -> attempt w out after) ->
    ∀ out after, retry_once w out after -> attempt w out after.
  Proof.
    intros Hstable out after [(_ & _ & Hok)|(fresh & Hcleared & Hnext)].
    - done.
    - by apply (Hstable fresh Hcleared).
  Qed.

  Corollary retry_restored w :
    (∀ fresh, recovered_state w fresh -> fresh = w) ->
    ∀ out after, retry_once w out after -> attempt w out after.
  Proof. intros Hstable. apply retry_refines. intros s Hs. by rewrite (Hstable s Hs). Qed.

  Theorem retry_exact w :
    (∀ fresh, recovered_state w fresh -> fresh = w) ->
    (∀ e mid, attempt w (Raised e) mid -> clear e mid w) ->
    ∀ out after, retry_once w out after <-> attempt w out after.
  Proof.
    intros Hstable Hclear out after. split; first by apply retry_restored.
    intros Hrun. destruct out as [y|e].
    - left. by exists y.
    - right. exists w. split; last done. exists e, after. by auto.
  Qed.

  Lemma immediate_at w x final :
    effect_at attempt w (Returned x) final ->
    effect_at retry_once w (Returned x) final.
  Proof.
    intros H out after. split.
    - intros [(_ & _ & Hrun)|(fresh & (e & mid & Hrun & _) & _)].
      + by apply H.
      + by apply H in Hrun as [Hbad _].
    - intros [-> ->]. left. exists x. split; last by apply H. done.
  Qed.

  Lemma retried_at w e mid fresh answer final :
    effect_at attempt w (Raised e) mid ->
    (forall after, clear e mid after <-> after = fresh) ->
    effect_at attempt fresh answer final ->
    effect_at retry_once w answer final.
  Proof.
    intros Hfirst Hclear Hnext out after. split.
    - intros [(v & -> & Hrun)|(ready & (err & stopped & Hrun & H) & Hrun2)].
      + by apply Hfirst in Hrun as [Hbad _].
      + apply Hfirst in Hrun as [[= ->] ->]. apply Hclear in H as ->. by apply Hnext.
    - intros [-> ->]. right. exists fresh. split; last by apply Hnext.
      exists e,mid. split; [by apply Hfirst | by apply Hclear].
  Qed.

  Context {B : Type}.
  Variable next : A -> effect W B E.

  (* The scope of the handler ends before the continuation. Even a
     raised exception from next can follow a committed first try. *)
  Theorem retry_then w out after :
    chain retry_once next w out after <->
    (∃ y mid, attempt w (Returned y) mid ∧ next y mid out after) ∨
    (∃ fresh, recovered_state w fresh ∧ chain attempt next fresh out after).
  Proof.
    split.
    - intros (r & mid & [(y & -> & Hfirst)|(fresh & Hrecover & Hsecond)] & Hnext).
      + left. by exists y, mid.
      + right. exists fresh. split; first done. by exists r, mid.
    - intros [(y & mid & Hfirst & Hnext)|(fresh & Hrecover & r & mid & Hsecond & Hnext)].
      + exists (Returned y), mid. split; last done. left. by exists y.
      + exists r, mid. split; last done. right. by exists fresh.
  Qed.
End Retry.
