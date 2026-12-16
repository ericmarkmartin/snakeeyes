From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution OpenExecution.
From SnakeEyes.Palladium Require Import ParticipantSum.

Section Open.
  Context {W Id E L M A B C D : Type}.
  Context {part : participant W Id E L A B} {host : participant W Id E M C D}.
  Variable e : participant_embedding part host.
  Variable calls : positional W Id E.

  (* The surrounding language can choose any meaning for nested
     calls. The member still runs every local step of its body. *)
  Lemma member_runs a σ out after :
    local_run host calls (member_code e a) σ out after <->
    local_run part calls a σ out after.
  Proof.
    split.
    - remember (member_code e a) as c eqn:Hc. intros Hr.
      induction Hr as [c s r t H|c s q t err r u H _ IH|
        c s f xs k t v mid r u H Hcall _ IH] in a,Hc |- *;
        subst c; apply (member_step e) in H as ([next err'|g ys b|reply] & Hop & Heq);
        try discriminate.
      + injection Heq as ->. by constructor.
      + injection Heq as -> ->. eapply LocalNext; [exact Hop|by apply IH].
      + injection Heq as -> -> ->. eapply LocalRequest; [exact Hop|exact Hcall|].
        apply IH. by rewrite member_resume.
    - induction 1 as [a s r t H|a s q t err r u H _ IH|
        a s f xs b t v mid r u H Hcall _ IH].
      + constructor. apply member_step. by exists (Respond r).
      + eapply LocalNext; last exact IH. apply member_step. by exists (Continue q err).
      + eapply LocalRequest with (k:=member_slot e b); [|exact Hcall|by rewrite member_resume].
        apply member_step. by exists (Request f xs b).
  Qed.

  Theorem member_entry key f xs w r u :
    local_entry host calls (member_label e key) f xs w r u <->
    local_entry part calls key f xs w r u.
  Proof. by rewrite /local_entry member_start member_runs. Qed.
End Open.

Section Closed.
  Context {W Id E Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Local Notation m := (stack_semantics p).

  Lemma program_local c σ out after :
    body_run p c σ out after <-> local_run (program_part p) (call m) c σ out after.
  Proof.
    split.
    - induction 1 as [c s r t H|c s q t err r u H _ IH|
        c s f xs k t v mid r u H Hcall _ _ IH].
      + by constructor.
      + eapply LocalNext; [exact H|exact IH].
      + eapply LocalRequest; [exact H|exact Hcall|exact IH].
    - induction 1 as [c s r t H|c s q t err r u H _ IH|
        c s f xs k t v mid r u H Hcall _ IH].
      + by constructor.
      + eapply BodyNext; [exact H|exact IH].
      + eapply BodyCall; [exact H|exact Hcall|exact IH].
  Qed.

  Context {L A B} {part : participant W Id E L A B}.
  Variable e : participant_embedding part (program_part p).

  Theorem executed_member key f xs w r u :
    enter m (member_label e key) f xs w r u <->
      local_entry part (call m) key f xs w r u.
  Proof.
    rewrite -(member_entry e (call m)) /local_entry. apply program_local.
  Qed.
End Closed.
