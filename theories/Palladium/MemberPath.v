From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionFrame FrameControl FrameSteps FlowPath ParticipantSum FrameMember.

(* Relate a source-level summary to the actual completed calls of
   a Python participant. Internal invocations remain relational. This
   is an equality for finite runs, independent of any safety proof. *)
Section Run.
  Context `{EqDecision Name} {W Id : Type}.

  Lemma frame_path_execution (body : expression_body Name Id) (api : expression_runtime W Id)
      xs e w action u :
    is_Some (lower_frame body xs) -> body_statement body = Expr.Return e ->
    expression_path api (body_pool body) Possible (body_locals body xs) e w action u ->
    ∀ out t, frame_execution body api xs w out t <-> action u out t.
  Proof.
    intros [code Hcode] Hexpr Hpath out t.
    rewrite (frame_execution_source _ _ _ _ _ _ _ Hcode) Hexpr /evaluate_return Hpath.
    split.
    - intros ([x|err] & after & Hrun & Hpost); destruct out; simpl in Hpost;
        destruct Hpost as [Heq Hstate]; simplify_eq; done.
    - intros Hr. exists out,t. split; first done. by destruct out.
  Qed.

  Context {Frame L A B Native C K : Type}.
  Variable api : expression_runtime W Id.
  Variable bodies : L -> expression_body Name Id.
  Variable host : participant W Id Id Frame A B.
  Variable member : participant_embedding (frame_participant api bodies) host.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation m := (stack_semantics (mixed choose host native)).
  Local Notation actual := (replace_calls api (call m)).

  Theorem member_path_execution key f xs e w action u :
    choose f xs w = PythonFrame (member_label member key) ->
    is_Some (lower_frame (bodies key) xs) ->
    body_statement (bodies key) = Expr.Return e ->
    expression_path actual (body_pool (bodies key)) Possible
      (body_locals (bodies key) xs) e w action u ->
    ∀ out t, call m f xs w out t <-> action u out t.
  Proof.
    intros Hsel Hcode Hbody Hpath out t. rewrite (call_selected m _ _ _ _ Hsel)
      (executed_frame_member api bodies host member choose native).
    by eapply frame_path_execution.
  Qed.
End Run.
