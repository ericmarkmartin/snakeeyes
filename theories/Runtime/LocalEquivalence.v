From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution OpenExecution.

(* Participants may use unrelated control and saved-frame types.
   At an entry, both get the same relation for their nested requests. *)
Definition equivalent_entries {W Id E Label C K D L}
    (p : participant W Id E Label C K) (q : participant W Id E Label D L) :=
  ∀ calls key f xs w r t, local_entry p calls key f xs w r t <->
    local_entry q calls key f xs w r t.

Section Mixed.
  Context {W Id E Frame Native A B C D A' B' C' D' : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable p : participant W Id E Frame A B.
  Variable q : participant W Id E Frame A' B'.
  Variable m : participant W Id E (option Native) C D.
  Variable n : participant W Id E (option Native) C' D'.
  Local Notation left := (stack_semantics (mixed choose p m)).
  Local Notation right := (stack_semantics (mixed choose q n)).
  Hypothesis Hhost : equivalent_entries p q.
  Hypothesis Hnative : equivalent_entries m n.

  Lemma equivalent_dispatch calls f xs w r t :
    local_dispatch choose p m calls f xs w r t <-> local_dispatch choose q n calls f xs w r t.
  Proof.
    unfold local_dispatch. destruct (choose f xs w) as [key|key|].
    - exact (Hhost calls key f xs w r t).
    - exact (Hnative calls (Some key) f xs w r t).
    - exact (Hnative calls None f xs w r t).
  Qed.

  (* Use least fixed point induction in each direction. Neither
     participant may assume that a circular request completes. *)
  Theorem replace_participants f xs w r t :
    call left f xs w r t <-> call right f xs w r t.
  Proof.
    split.
    - refine (call_induction choose p m (call right) _ f xs w r t).
      intros g ys u s z H. apply completed_fixpoint. by apply equivalent_dispatch.
    - refine (call_induction choose q n (call left) _ f xs w r t).
      intros g ys u s z H. apply completed_fixpoint. by apply equivalent_dispatch.
  Qed.
  Lemma replace_body c σ r t :
    body_run (mixed choose p m) c σ r t <-> local_body p m (call right) c σ r t.
  Proof.
    split.
    - apply body_induction. intros g ys u s z H.
      apply completed_fixpoint. by apply equivalent_dispatch.
    - apply local_body_sound. intros g ys u s z. by apply replace_participants.
  Qed.
End Mixed.

Lemma same_entries {W Id E Label C K} (p : participant W Id E Label C K) :
  equivalent_entries p p.
Proof. by intros calls key f xs w r t. Qed.

Lemma body_fixpoint {W Id E Frame Native A B C D}
    (choose : Id -> list Id -> W -> destination Frame Native)
    (p : participant W Id E Frame A B) (m : participant W Id E (option Native) C D)
    c σ r t :
  let program := mixed choose p m in
  body_run program c σ r t <-> local_body p m (call (stack_semantics program)) c σ r t.
Proof. exact (replace_body choose p p m m (same_entries p) (same_entries m) c σ r t). Qed.
