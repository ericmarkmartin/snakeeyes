From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CallStack Participants.
From SnakeEyes.Palladium Require Import Expression FrameControl Segment ParticipantSum.

Definition direct_member {W Id E L A B} (part : participant W Id E L A B) :
    participant_embedding part part.
Proof.
  refine {| member_label := id; member_code := id; member_slot := id |}; try done.
  intros c σ act w. split.
  - intros H. exists act. split; first done. by destruct act.
  - intros ([q err|f xs k|r] & H & ->); exact H.
Defined.

(* A segment can be reused through any number of additional wrappers.
   In particular a test expression may call an adapter on this stack. *)
Definition hosted_segment {W Id L M A B C D}
    {api : expression_runtime W Id}
    {part : participant W Id Id L A B} {host : participant W Id Id M C D}
    (e : participant_embedding part host) (seg : segment api part) : segment api host.
Proof.
  refine {| embed_code := member_code e ∘ embed_code seg;
            embed_save := member_slot e ∘ embed_save seg |}.
  - intros table inputs stack code σ act w c. cbn [compose].
    rewrite (member_step e). split.
    + intros (cmd & H & ->). apply (segment_move seg) in H as (q & Hq & ->).
      exists q. split; first done. by destruct q.
    + intros (q & Hq & ->). exists (map_command (embed_code seg) (embed_save seg) q).
      split; first by apply segment_move; exists q. by destruct q.
  - intros k out. by rewrite /= (member_resume e) (segment_restore seg).
Defined.
