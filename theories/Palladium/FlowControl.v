From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame FrameControl Segment BlockControl Flow.

Definition flow_code Id := (frame_code Id * routes)%type.
Definition flow_save Id := (frame_save Id * routes)%type.
Definition begin_routes {Id} (table : pools Id) inputs program : flow_code Id :=
  (FrameCode table inputs (Evaluating [] (route_head program)),program).

Definition start_routine `{EqDecision Name} {Id} (b : Flow.routine Name Id) xs :=
  begin_routes (Flow.table b) (body_inputs xs) (default (ExitRoute []) (lower_routine b xs)).

Definition resume_flow {Id} (saved : flow_save Id) (out : api_result Id Id) :=
  (resume_frame saved.1 out,saved.2).

Definition with_routes {A : Type} (program : routes) (c : A) := (c,program).

(* Only the completed test value is inspected. A request suspends the
   full control point and pending errors do not take either branch. *)
Definition step_flow {W Id} (api : expression_runtime W Id) (boolean : Id -> option bool)
    (current : flow_code Id) σ (act : command Id Id (flow_code Id) (flow_save Id)) t :=
  let '(FrameCode table inputs process,path) := current in
  match process with
  | Evaluating _ _ =>
      ∃ cmd, step_frame api current.1 σ cmd t ∧
        act = map_command (with_routes path) (with_routes path) cmd
  | Complete out =>
      match out, path with
      | Returned v, BindRoute _ rest =>
          σ = (t,None) ∧ act = Continue (begin_routes table (v :: inputs) rest) None
      | Returned v, TestRoute _ yes no =>
          ∃ b, branch_bit boolean v = Some b ∧ σ = (t,None) ∧
            act = Continue (begin_routes table inputs (select_arm b yes no)) None
      | _, _ => responds out σ act t
      end
  end.

Definition flow_participant `{EqDecision Name} {W Id Frame} (api : expression_runtime W Id)
    boolean (bodies : Frame -> Flow.routine Name Id) :
    participant W Id Id Frame (flow_code Id) (flow_save Id) :=
  Participant (λ key _ xs, start_routine (bodies key) xs) (step_flow api boolean) resume_flow.

Definition flow_segment `{EqDecision Name} {W Id Frame} (api : expression_runtime W Id)
    boolean (bodies : Frame -> Flow.routine Name Id) (program : routes) :
    segment api (flow_participant api boolean bodies).
Proof.
  refine {| embed_code := with_routes program; embed_save := with_routes program |}; done.
Defined.

Lemma start_routes `{EqDecision Name} {Id} (b : Flow.routine Name Id) xs program :
  lower_routine b xs = Some program ->
  start_routine b xs = begin_routes (Flow.table b) (body_inputs xs) program.
Proof. intros H. by rewrite /start_routine H. Qed.

Lemma flow_rejected `{EqDecision Name} {W Id} (api : expression_runtime W Id) boolean
    (b : Flow.routine Name Id) xs σ act t :
  lower_routine b xs = None -> ¬ step_flow api boolean (start_routine b xs) σ act t.
Proof.
  intros H. rewrite /start_routine H. intros (cmd & Hmove & _).
  inversion Hmove; subst. match goal with H : expression_step _ _ _ _ _ _ _ |- _ => inversion H end.
Qed.

Lemma missing_boolean {W Id} (api : expression_runtime W Id) boolean table inputs x
    code yes no σ act t :
  boolean x = None ->
  ¬ step_flow api boolean
    (FrameCode table inputs (Complete (Returned (ObjectValue x))), TestRoute code yes no) σ act t.
Proof. by intros H (b & Hb & _); change (boolean x = Some b) in Hb; rewrite H in Hb. Qed.
