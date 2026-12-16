From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution OpenExecution.
From SnakeEyes.Palladium Require Import ParticipantSum MemberRuns SegmentRuns.

(* A pure runtime decision either returns a value or error immediately,
   or invokes a selected callable and forwards the entire outcome. No
   assumption of termination or determinism is made about that call. *)
Inductive tail_decision (Id E : Type) :=
  | AnswerNow (out : api_result Id E)
  | ForwardCall (callee : Id) (arguments : list Id).
Arguments AnswerNow {Id E} _.
Arguments ForwardCall {Id E} _ _.

Definition tail_action {W Id E} (calls : positional W Id E) (d : tail_decision Id E) :=
  match d with
  | AnswerNow r => λ w out t, out = r ∧ t = w
  | ForwardCall f xs => calls f xs
  end.

Inductive tail_code (Label Id E : Type) :=
  | ChooseCall (label : Label) (args : list Id)
  | PassResult (out : api_result Id E).
Arguments ChooseCall {Label Id E} _ _.
Arguments PassResult {Label Id E} _.

Section Service.
  Context {W Label Id E : Type}.
  Variable select_call : W -> Label -> list Id -> tail_decision Id E.
  Local Notation code := (tail_code Label Id E).
  Local Notation signal := (command Id E code unit).

  Definition tail_command (d : tail_decision Id E) : signal :=
    match d with
    | AnswerNow r => Respond r
    | ForwardCall f xs => Request f xs tt
    end.

  Inductive tail_step : code -> W * option E -> signal -> W -> Prop :=
    | BeginTail w label args :
        tail_step (ChooseCall label args) (w,None) (tail_command (select_call w label args)) w
    | ReturnTail r w :
        tail_step (PassResult r) (w,pending r) (Respond r) w.

  Definition tail_service : participant W Id E Label code unit :=
    Participant (λ key _, ChooseCall key) tail_step (λ _, PassResult).

  Lemma local_pass_result calls w r out t :
    local_run tail_service calls (PassResult r) (w,pending r) out t <->
      out = r ∧ t = w.
  Proof.
    split; last by intros [-> ->]; constructor; constructor.
    inversion 1 as [c s v u Hstep|c s q u e v a Hstep Hmore|
      c s f xs k u b mid v a Hstep Hcall Hrest]; subst; inversion Hstep; subst; done.
  Qed.

  Theorem local_tail calls key adapter raw w r t :
    local_entry tail_service calls key adapter raw w r t <->
      tail_action calls (select_call w key raw) w r t.
  Proof.
    rewrite /local_entry local_once. cbn [launch tail_service]. split.
    - intros (cmd & u & Hmove & Hnext).
      inversion Hmove; subst. destruct (select_call u key raw) as [now|f args].
      { destruct Hnext as [-> ->]. done. }
      destruct Hnext as (result & mid & Hcall & Hrest).
      apply local_pass_result in Hrest as [-> ->]. done.
    - intros H. exists (tail_command (select_call w key raw)),w. split; first constructor.
      destruct (select_call w key raw) as [now|f args].
      { destruct H as [-> ->]. done. }
      exists r,t. split; first done. by apply local_pass_result.
  Qed.

  Context {Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Variable member : participant_embedding tail_service (program_part p).
  Local Notation m := (stack_semantics p).

  Theorem member_tail key adapter raw w r t :
    enter m (member_label member key) adapter raw w r t <->
      tail_action (call m) (select_call w key raw) w r t.
  Proof. rewrite (executed_member p member). apply local_tail. Qed.

  Corollary selected_tail key adapter raw w :
    select p adapter raw w = member_label member key ->
    ∀ r t, call m adapter raw w r t <->
      tail_action (call m) (select_call w key raw) w r t.
  Proof. intros H r t. rewrite (call_selected m _ _ _ _ H). apply member_tail. Qed.
End Service.
