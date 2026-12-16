From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame FrameControl Segment Block.

Definition block_code Id := (frame_code Id * option segments)%type.
Definition block_save Id := (frame_save Id * option segments)%type.

Definition keep_segment {A : Type} (tail : option segments) (active : A) := (active,tail).
Definition begin_segments {Id} (table : pools Id) inputs program : block_code Id :=
  (FrameCode table inputs (Evaluating [] (segment_head program)),following_segments program).

Definition start_block `{EqDecision Name} {Id} (b : local_block Name Id) xs :=
  begin_segments (body_pool (returning b)) (body_inputs xs)
    (default (ReturnCode []) (lower_block b xs)).

Definition resume_block {Id} (saved : block_save Id) (out : api_result Id Id) :=
  (resume_frame saved.1 out,saved.2).

Definition responds {W Id A B} (r : expression_result Id) σ (act : command Id Id A B) (t : W) :=
  ∃ out, r = tagged_exit ObjectValue out ∧ σ = (t,pending out) ∧ act = Respond out.

(* A store is a local transition. It makes no call and never boxes
   a scalar. Exceptions bypass every remaining initializer. *)
Definition step_block {W Id} (api : expression_runtime W Id)
    (current : block_code Id) σ (act : command Id Id (block_code Id) (block_save Id)) t :=
  let '(FrameCode table inputs process,tail) := current in
  match process with
  | Evaluating _ _ =>
      ∃ cmd, step_frame api current.1 σ cmd t ∧
        act = map_command (keep_segment tail) (keep_segment tail) cmd
  | Complete out =>
      match out, tail with
      | Returned v, Some rest =>
          σ = (t,None) ∧ act = Continue (begin_segments table (v :: inputs) rest) None
      | _, _ => responds out σ act t
      end
  end.

Definition block_participant `{EqDecision Name} {W Id Frame} (api : expression_runtime W Id)
    (bodies : Frame -> local_block Name Id) :
    participant W Id Id Frame (block_code Id) (block_save Id) :=
  Participant (λ key _ xs, start_block (bodies key) xs) (step_block api) resume_block.

Definition block_segment `{EqDecision Name} {W Id Frame} (api : expression_runtime W Id)
    (bodies : Frame -> local_block Name Id) (tail : option segments) :
    segment api (block_participant api bodies).
Proof.
  refine {| embed_code := keep_segment tail; embed_save := keep_segment tail |}; done.
Defined.

Lemma block_lowered `{EqDecision Name} {Id} (b : local_block Name Id) xs program :
  lower_block b xs = Some program ->
  start_block b xs = begin_segments (body_pool (returning b)) (body_inputs xs) program.
Proof. intros H. by rewrite /start_block H. Qed.

Lemma block_rejected `{EqDecision Name} {W Id} (api : expression_runtime W Id)
    (b : local_block Name Id) xs σ act after :
  lower_block b xs = None -> ¬ step_block api (start_block b xs) σ act after.
Proof.
  intros H. rewrite /start_block H. intros (cmd & Hmove & _).
  inversion Hmove; subst. match goal with H : expression_step _ _ _ _ _ _ _ |- _ => inversion H end.
Qed.
