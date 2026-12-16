From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution
  OpenExecution.
From SnakeEyes.Palladium Require Import ParticipantSum MemberRuns SegmentRuns FallbackControl.

Section Runs.
  Context {W L Id E : Type}.
  Variable choose : W -> L -> list Id -> Id * option Id.
  Variable matches : E -> bool.
  Variable clear : E -> W -> W -> Prop.
  Local Notation part := (fallback_service choose matches clear).
  Variable calls : positional W Id E.
  Local Notation step := (local_run part calls).

  Lemma local_delivery saved reply w r t :
    retry_target matches saved reply = None ->
    step (InspectReply saved reply) (w,pending reply) r t <-> r = reply ∧ t = w.
  Proof.
    intros H. split.
    - rewrite local_once. intros (cmd & u & Hstep & Hnext).
      inversion Hstep; subst; [by destruct Hnext as [-> ->]|congruence].
    - intros [-> ->]. constructor. by apply DeliverStep.
  Qed.

  Lemma local_saved g raw w r t :
    step (InvokeSaved g raw) (w,None) r t <-> calls g raw w r t.
  Proof.
    split.
    - rewrite local_once. intros (cmd & u & Hstep & Hnext). inversion Hstep; subst.
      destruct Hnext as (reply & mid & Hcall & Hdone).
      apply (local_delivery None reply mid r t eq_refl) in Hdone as [-> ->]. done.
    - intros H. eapply LocalRequest; [apply BackupStep|exact H|].
      constructor. by apply DeliverStep.
  Qed.

  Lemma local_finish_pair saved reply w r t :
    step (InspectReply saved reply) (w,pending reply) r t <->
      finish_pair matches clear calls saved reply w r t.
  Proof.
    unfold finish_pair.
    destruct (retry_target matches saved reply) as [[[g raw] e]|] eqn:Htarget;
      last by apply local_delivery.
    split.
    - rewrite local_once. intros (cmd & u & Hstep & Hnext).
      inversion Hstep as [| |a b c f xs err next Hchoice Hclear|]; subst; first congruence.
      rewrite Htarget in Hchoice. injection Hchoice as <- <- <-.
      exists u. by apply local_saved in Hnext.
    - intros (u & Hclear & Hrun). eapply LocalNext.
      + exact (DiscardStep choose matches clear w saved reply g raw e u Htarget Hclear).
      + by apply local_saved.
  Qed.

  Lemma local_fallback key adapter raw w r t :
    local_entry part calls key adapter raw w r t <->
    fallback_action choose matches clear calls key raw w r t.
  Proof.
    rewrite /local_entry /fallback_action. cbn [launch fallback_service].
    split.
    - rewrite local_once. intros (cmd & u & Hstep & Hnext).
      inversion Hstep; subst. destruct Hnext as (reply & mid & Hcall & Hrun).
      exists reply,mid. split; first done. by apply local_finish_pair.
    - intros (reply & mid & Hcall & Hrest).
      eapply LocalRequest; [apply CaptureStep|exact Hcall|by apply local_finish_pair].
  Qed.

End Runs.

Section Closed.
  Context {W L Id E Frame Native C K : Type}.
  Variable choose : W -> L -> list Id -> Id * option Id.
  Variable matches : E -> bool.
  Variable clear : E -> W -> W -> Prop.
  Local Notation part := (fallback_service choose matches clear).
  Variable p : procedures W Id E Frame Native C K.
  Variable member : participant_embedding part (program_part p).
  Local Notation m := (stack_semantics p).

  Lemma member_fallback key adapter raw w r t :
    enter m (member_label member key) adapter raw w r t <->
      fallback_action choose matches clear (call m) key raw w r t.
  Proof. rewrite (executed_member p member). apply local_fallback. Qed.

  Theorem selected_fallback key adapter raw w :
    select p adapter raw w = member_label member key ->
    ∀ r t, call m adapter raw w r t <->
      fallback_action choose matches clear (call m) key raw w r t.
  Proof. intros H r t. rewrite (call_selected m _ _ _ _ H). apply member_fallback. Qed.
End Closed.
