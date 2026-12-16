From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Phases PhaseRuns PrimitiveJob ManagerJobs
  StatementSlots WithTailRuns.

(* The runtime supplies the error for a bare raise with no active
   exception. It can update the world and can itself run out of
   resources. Each permitted outcome is an exception identity. *)
Definition inactive_service (W Id : Type) := W -> Id -> W -> Prop.
Definition inactive_unavailable {W Id} : inactive_service W Id := λ _ _ _, False.

Section Raise.
  Context {W Id : Type}.
  Variable missing : inactive_service W Id.
  Variable s : handler_stack Id.

  Definition raise_error (w : W) e t :=
    match visible_handler s with
    | Some a => e = a ∧ t = w
    | None => missing w e t
    end.
  Definition raise_ready w := ∃ e t, raise_error w e t.
  Definition bare_raise (xs : list Id) w (out : local_result Id Id Id) t :=
    ∃ e, raise_error w e t ∧ out = (xs,Raised e).

  Lemma raise_active w e :
    visible_handler s = Some e -> raise_ready w.
  Proof. intros He. exists e,w. by rewrite /raise_error He. Qed.

  Lemma raise_same xs w e out t :
    visible_handler s = Some e ->
    bare_raise xs w out t <-> out = (xs,Raised e) ∧ t = w.
  Proof.
    intros He. rewrite /bare_raise /raise_error He. split.
    - by intros (x & [-> ->] & ->).
    - intros [-> ->]. by exists e.
  Qed.

  Definition raise_step xs (σ : W * option Id) out (τ : W * option Id) :=
    σ.2 = None ∧ bare_raise xs σ.1 out τ.1 ∧ τ.2 = local_pending out.
  Definition raise_job xs := primitive_job (raise_step xs).

  Lemma raise_exact xs w :
    job_effect (raise_job xs) w None (bare_raise xs w) local_pending.
  Proof.
    intros out [u err]. rewrite /raise_job primitive_run /raise_step /=. split.
    - intros (_ & H & ->). by exists u.
    - by intros (v & Hv & [= -> ->]).
  Qed.
End Raise.

Lemma unavailable_requires_handler {W Id} (s : handler_stack Id) (w : W) :
  raise_ready inactive_unavailable s w <-> ∃ e, visible_handler s = Some e.
Proof.
  split.
  - intros (e & t & H). unfold raise_error in H.
    destruct (visible_handler s) as [x|]; [by exists x|done].
  - intros (e & He). by apply (raise_active _ _ _ e).
Qed.

(* One implementation keeps a designated RuntimeError ready. A
   runtime can instead supply an allocating or failing relation. *)
Definition reserved_error {W Id : Type} (x : Id) : inactive_service W Id :=
  λ w e t, e = x ∧ t = w.

Lemma reserved_ready {W Id} x (s : handler_stack Id) (w : W) :
  raise_ready (reserved_error x) s w.
Proof.
  unfold raise_ready, raise_error. destruct (visible_handler s) as [e|].
  - by exists e,w.
  - by exists x,w.
Qed.
