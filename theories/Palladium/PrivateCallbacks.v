From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  NativeExamples NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl ExpressionProduct
  FrameExtension.

(* A binding can record calls handled by its external service. Only
   that service changes the log. Python locals, suspended arguments
   and delegated calls share the public object identities. *)
Section Binding.
  Context {W Id S : Type}.
  Variable record_call : Id -> list Id -> S -> S.
  Variable fallback : positional W Id Id.

  Definition logging_service : positional (W*S) Id Id :=
    λ f xs v out t, fallback f xs v.1 out t.1 ∧ t.2 = record_call f xs v.2.

  Definition record_step (code : native_code Id Id) (s : S) :=
    match code with
    | ExternalBody f xs => record_call f xs s
    | _ => s
    end.

  Lemma logging_callback c w s e act u t :
    step_callback logging_service c ((w,s),e) act (u,t) <->
    step_callback fallback c (w,e) act u ∧ t = record_step c s.
  Proof.
    split.
    - inversion 1; subst; try by split; constructor.
      match goal with H : logging_service _ _ _ _ _ |- _ =>
        destruct H as [Hrun Ht] end.
      split; [by constructor|done].
    - intros [H ->]. inversion H; subst; constructor; done.
  Qed.

  Context `{EqDecision Name} {Frame : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Local Notation original := (mixed choose (frame_participant api bodies) (callbacks fallback)).
  Definition logging_choice f xs (v : W*S) := choose f xs v.1.
  Definition logging_program := mixed logging_choice
    (frame_participant (extend_expression S api) bodies) (callbacks logging_service).
  Local Notation code := (frame_code Id + native_code Id Id)%type.
  Local Notation caller := (frame_save Id + unit)%type.

  Definition record_body (c : code) (s : S) :=
    match c with inr n => record_step n s | inl _ => s end.

  Lemma logging_body c w s e act u t :
    progress_body logging_program c ((w,s),e) act (u,t) <->
    progress_body original c (w,e) act u ∧ t = record_body c s.
  Proof.
    split.
    - destruct c as [c|c]; intros (op & H & ->).
      + apply frame_step_product in H as [H ->]. split; last done. by exists op.
      + apply logging_callback in H as [H ->]. split; last done. by exists op.
    - destruct c as [c|c]; intros [(op & H & ->) ->]; exists op; split; try reflexivity.
      + by apply frame_step_product.
      + by apply logging_callback.
  Qed.

  Definition record_control (q : control Id Id code caller) (s : S) :=
    match q with Executing c _ => record_body c s | _ => s end.

  Lemma logging_start f xs w s :
    begin_body logging_program (select logging_program f xs (w,s)) f xs =
      begin_body original (select original f xs w) f xs.
  Proof.
    change (begin_body logging_program (choose f xs w) f xs =
      begin_body original (choose f xs w) f xs).
    by destruct (choose f xs w).
  Qed.

  Lemma logging_resume k out :
    resume_body logging_program k out = resume_body original k out.
  Proof. by destruct k. Qed.

  (* Exactly one step on either side, including call and return
     boundaries. Even a failing external call records its invocation. *)
  Theorem logging_step q w s e q' u t e' :
    stack_step logging_program q ((w,s),e) q' ((u,t),e') <->
    stack_step original q (w,e) q' (u,e') ∧ t = record_control q s.
  Proof.
    split.
    - inversion 1; subst; rewrite ?logging_start ?logging_resume; try by split; constructor.
      match goal with H : progress_body _ _ _ _ _ |- _ =>
        apply logging_body in H as [H ->] end.
      split; last done. by apply BodyStep.
    - intros [H ->]. inversion H; subst.
      + rewrite -(logging_start _ _ _ s). constructor.
      + apply BodyStep. by apply logging_body.
      + rewrite -logging_resume. constructor.
      + constructor.
  Qed.
End Binding.
