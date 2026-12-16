From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution OpenExecution.

(* Interpret a native entry with an arbitrary relation for its
   subcalls. This lets a proof over a concrete stack be used as
   one case of call_induction, without postulating a recursive spec. *)
Section Host.
  Context {W Id E Native C D : Type}.
  Variable calls : positional W Id E.
  Variable native : participant W Id E (option Native) C D.

  Definition answer : participant W Id E unit (Id * list Id) (Id * list Id) :=
    Participant (λ _ f xs, (f,xs))
      (λ a σ act u, ∃ r, σ.2 = None ∧ calls a.1 a.2 σ.1 r u ∧ act = Respond r)
      (λ a _, a).

  Definition refer (_ : Id) (_ : list Id) (_ : W) : destination unit Native := PythonFrame tt.
  Local Notation p := (mixed refer answer native).
  Definition with_calls := stack_semantics p.

  Lemma local_answers P f xs w r u :
    local_dispatch refer answer native P f xs w r u <-> calls f xs w r u.
  Proof.
    change (local_run answer P (f,xs) (w,None) r u <-> calls f xs w r u).
    split.
    - inversion 1; subst; match goal with H : move _ _ _ _ _ |- _ =>
        destruct H as (v & _ & H & Heq); try discriminate end.
      by injection Heq as ->.
    - intros H. constructor. by exists r.
  Qed.

  Lemma called f xs w r u :
    call with_calls f xs w r u <-> calls f xs w r u.
  Proof. rewrite completed_fixpoint. by apply local_answers. Qed.

  Lemma native_local c σ r u :
    local_run native calls c σ r u <-> body_run p (inr c) σ r u.
  Proof.
    split.
    - intros H. apply (local_body_sound refer answer native calls); last done.
      intros. by apply called.
    - intros H. refine (body_induction refer answer native calls _ (inr c) σ r u H).
      intros f xs w v z. apply local_answers.
  Qed.
  Lemma entry_with_calls k f xs w r u :
    local_entry native calls (Some k) f xs w r u <->
    enter with_calls (NativeEntry k) f xs w r u.
  Proof. apply native_local. Qed.

  Lemma fallback_with_calls f xs w r u :
    local_entry native calls None f xs w r u <->
    enter with_calls OtherEntry f xs w r u.
  Proof. apply native_local. Qed.
End Host.
