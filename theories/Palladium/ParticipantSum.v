From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.

(* Group participants on either side of a shared stack. A group
   delegates launch to one member and preserves that choice in the
   representation of its code and every suspended return address. *)
Section Sum.
  Context {W Id E L M A B C D : Type}.
  Variable left : participant W Id E L A B.
  Variable right : participant W Id E M C D.
  Local Notation code := (A + C)%type.
  Local Notation slot := (B + D)%type.

  Definition start_member (label : L + M) f xs : code :=
    match label with
    | inl l => inl (launch left l f xs)
    | inr r => inr (launch right r f xs)
    end.
  Definition member_move (c : code) σ (cmd : command Id E code slot) w :=
    match c with
    | inl a => ∃ op, move left a σ op w ∧ cmd = map_command inl inl op
    | inr b => ∃ op, move right b σ op w ∧ cmd = map_command inr inr op
    end.
  Definition restore_member (k : slot) r : code :=
    match k with
    | inl a => inl (restore left a r)
    | inr b => inr (restore right b r)
    end.
  Definition participant_sum := Participant start_member member_move restore_member.
End Sum.

(* The two directions of the step law matter. In particular a host
   cannot insert extra effects or select just one favorable outcome. *)
Record participant_embedding {W Id E L M A B C D}
    (part : participant W Id E L A B) (host : participant W Id E M C D) := {
  member_label : L -> M;
  member_code : A -> C;
  member_slot : B -> D;
  member_start l f xs :
    launch host (member_label l) f xs = member_code (launch part l f xs);
  member_step a σ cmd w :
    move host (member_code a) σ cmd w <->
      ∃ op, move part a σ op w ∧ cmd = map_command member_code member_slot op;
  member_resume b r :
    restore host (member_slot b) r = member_code (restore part b r)
}.
Arguments member_label {W Id E L M A B C D part host} _.
Arguments member_code {W Id E L M A B C D part host} _.
Arguments member_slot {W Id E L M A B C D part host} _.
Arguments member_start {W Id E L M A B C D part host} _.
Arguments member_step {W Id E L M A B C D part host} _.
Arguments member_resume {W Id E L M A B C D part host} _.

Section Members.
  Context {W Id E L M N A B C D G J : Type}.
  Variable left : participant W Id E L A B.
  Variable right : participant W Id E M C D.

  Definition left_member : participant_embedding left (participant_sum left right).
  Proof. refine {| member_label := inl; member_code := inl; member_slot := inl |}; done. Defined.

  Definition right_member : participant_embedding right (participant_sum left right).
  Proof. refine {| member_label := inr; member_code := inr; member_slot := inr |}; done. Defined.

  Context {P : participant W Id E N G J}.
  Definition nested_member (e : participant_embedding left right)
      (outer : participant_embedding right P) : participant_embedding left P.
  Proof.
    refine {| member_label := member_label outer ∘ member_label e;
      member_code := member_code outer ∘ member_code e;
      member_slot := member_slot outer ∘ member_slot e |}.
    - intros. by rewrite /= !member_start.
    - intros. rewrite /= (member_step outer). split.
      + intros (q & H & ->). apply (member_step e) in H as (act & Hact & ->).
        exists act. split; first done. by destruct act.
      + intros (act & Hact & ->).
        exists (map_command (member_code e) (member_slot e) act).
        split; first by apply member_step; exists act. by destruct act.
    - intros. by rewrite /= !member_resume.
  Defined.
End Members.
Arguments nested_member {W Id E L M N A B C D G J left right P} _ _.

Definition program_part {W Id E Frame Native C K}
    (p : procedures W Id E Frame Native C K) :=
  Participant (begin_body p) (progress_body p) (resume_body p).

Section Host.
  Context {W Id E Frame Native A B C D : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable python : participant W Id E Frame A B.
  Variable native : participant W Id E (option Native) C D.
  Local Notation p := (program_part (mixed choose python native)).

  Definition python_member : participant_embedding python p.
  Proof.
    refine {| member_label := PythonFrame; member_code := inl; member_slot := inl |}; done.
  Defined.

  Definition native_member : participant_embedding native p.
  Proof.
    refine {| member_label := λ entry,
        match entry with Some k => NativeEntry k | None => OtherEntry end;
      member_code := inr; member_slot := inr |}; try done.
    by intros [k|].
  Defined.
End Host.
