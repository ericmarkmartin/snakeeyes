From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame FrameControl.

(* While an expression is running, an enclosing language may save
   additional control data. Both directions of segment_move matter.
   No participant can add a successor that the interpreter omitted.
   The enclosing language decides what to do with Complete. *)
Record segment {W Id Frame A B : Type} (api : expression_runtime W Id)
    (python : participant W Id Id Frame A B) := Segment {
  embed_code : frame_code Id -> A;
  embed_save : frame_save Id -> B;
  segment_move table inputs stack code σ act w :
    let c := FrameCode table inputs (Evaluating stack code) in
    move python (embed_code c) σ act w <->
      ∃ cmd, step_frame api c σ cmd w ∧ act = map_command embed_code embed_save cmd;
  segment_restore slot r :
    restore python (embed_save slot) r = embed_code (resume_frame slot r)
}.
Arguments embed_code {W Id Frame A B api python} _.
Arguments embed_save {W Id Frame A B api python} _.
Arguments segment_move {W Id Frame A B api python} _.
Arguments segment_restore {W Id Frame A B api python} _.

Definition single_segment `{EqDecision Name} {W Id Frame}
    (api : expression_runtime W Id) (bodies : Frame -> expression_body Name Id) :
    segment api (frame_participant api bodies).
Proof.
  refine {| embed_code := id; embed_save := id |}; last done.
  intros table inputs stack code σ act w c. split.
  - intros Hmove. exists act. split; first done. by destruct act.
  - intros ([q err|f xs k|out] & Hmove & ->); exact Hmove.
Defined.
