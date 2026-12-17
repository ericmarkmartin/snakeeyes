From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack
  Participants CallExecution OpenExecution.
From SnakeEyes.Palladium Require Import ParticipantSum MemberRuns SegmentRuns GetattrService.

Section Runs.
  Context {W Id E : Type}.
  Variable reader : W -> Id.
  Variable missing : E -> bool.
  Variable clear : E -> W -> W -> Prop.
  Variable arity : list Id -> W -> E -> W -> Prop.
  Local Notation part := (AttrService.service reader missing clear arity).
  Local Notation finish := (AttrService.finish missing clear).
  Local Notation resume := (@AttrService.Resume Id E).
  Variable calls : positional W Id E.

  Lemma local_getattr_reply saved reply w r t :
    local_run part calls (resume saved reply) (w,pending reply) r t <->
      finish saved reply w r t.
  Proof.
    rewrite /AttrService.finish. split.
    - rewrite local_once. intros (cmd & u & Hstep & Hnext).
      inversion Hstep as [| |s v a Hnone|s v a d e b Hmatch Hclear]; subst;
        destruct Hnext as [Heq Hout]; subst; [by rewrite Hnone|by rewrite Hmatch].
    - destruct (AttrService.recover missing saved reply) as [[d e]|] eqn:Hresult.
      + intros [-> Hclear]. constructor. by eapply AttrService.UseDefault.
      + intros [-> ->]. constructor. by apply AttrService.Forward.
  Qed.

  Theorem local_getattr adapter raw w r t :
    local_entry part calls tt adapter raw w r t <->
      AttrService.action reader missing clear arity calls raw w r t.
  Proof.
    rewrite /local_entry /AttrService.action. cbn [launch AttrService.service].
    split.
    - rewrite local_once. intros (cmd & u & Hstep & Hnext).
      inversion Hstep as [xs a x n d Hargs|xs a e b Hargs Hfail| |]; subst;
        rewrite Hargs.
      + destruct Hnext as (reply & mid & Hrun & Hresume).
        exists reply,mid. split; first done. by apply local_getattr_reply.
      + destruct Hnext as [Heq Hout]. subst. by exists e.
    - destruct (AttrService.unpack raw) as [[[x n] saved]|] eqn:Hargs.
      + intros (reply & mid & Hrun & Hnext). eapply LocalRequest.
        * exact (AttrService.Begin reader missing clear arity raw w x n saved Hargs).
        * exact Hrun.
        * by apply local_getattr_reply.
      + intros (e & -> & Herr). constructor. by apply AttrService.Invalid.
  Qed.

  (* These two rules preserve lookup effects on either path. A failed
     lookup without a default never attempts to clear a pending error. *)
  Lemma getattr_forward x n d w answer after :
    effect_at (calls (reader w) [x;n]) w answer after ->
    AttrService.recover missing (Some d) answer = None ->
    effect_at (AttrService.action reader missing clear arity calls [x;n;d]) w answer after.
  Proof.
    intros Hrun Hpass r t. split.
    - intros (reply & mid & Hcall & Hfinish). apply Hrun in Hcall as [-> ->].
      by rewrite /AttrService.finish Hpass in Hfinish.
    - intros [-> ->]. exists answer,after. split; first by apply Hrun.
      by rewrite /AttrService.finish Hpass.
  Qed.

  Lemma getattr_default x n d w e mid :
    effect_at (calls (reader w) [x;n]) w (Raised e) mid ->
    missing e = true ->
    ∀ r t, AttrService.action reader missing clear arity calls [x;n;d] w r t <->
      r = Returned d ∧ clear e mid t.
  Proof.
    intros Hrun Hmatch r t. split.
    - intros (reply & u & Hcall & Hfinish). apply Hrun in Hcall as [-> ->].
      by rewrite /AttrService.finish /AttrService.recover Hmatch in Hfinish.
    - intros [-> Hclear]. exists (Raised e),mid. split; first by apply Hrun.
      by rewrite /AttrService.finish /AttrService.recover Hmatch.
  Qed.
End Runs.

Section Closed.
  Context {W Id E Frame Native C K : Type}.
  Variable reader : W -> Id.
  Variable missing : E -> bool.
  Variable clear : E -> W -> W -> Prop.
  Variable arity : list Id -> W -> E -> W -> Prop.
  Local Notation part := (AttrService.service reader missing clear arity).
  Variable p : procedures W Id E Frame Native C K.
  Variable member : participant_embedding part (program_part p).
  Local Notation m := (stack_semantics p).

  Lemma member_getattr adapter raw w r t :
    enter m (member_label member tt) adapter raw w r t <->
      AttrService.action reader missing clear arity (call m) raw w r t.
  Proof. rewrite (executed_member p member). apply local_getattr. Qed.

  Theorem selected_getattr adapter raw w :
    select p adapter raw w = member_label member tt ->
    ∀ r t, call m adapter raw w r t <->
      AttrService.action reader missing clear arity (call m) raw w r t.
  Proof. intros H r t. rewrite (call_selected m _ _ _ _ H). apply member_getattr. Qed.
End Closed.
