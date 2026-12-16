From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Phases PhaseRuns StageJob ManagerJobs
  StatementSlots WithTail WithTailRuns.

(* The exception target gets a local only in the selected suite.
   Lowering needs a flag, not its source name. Outside the handler
   that name must be unbound. The checker rejects parameters with
   the same name since the outer vector has no unbound sentinel. *)
Definition arm_names {Name} (target : option Name) (names : list Name) :=
  match target with Some x => x::names | None => names end.
Definition arm_slot {Name} (target : option Name) :=
  match target with Some _ => true | None => false end.
Definition arm_fresh `{EqDecision Name} (target : option Name) (names : list Name) :=
  match target with Some x => bool_decide (x ∉ names) | None => true end.
Definition arm_inputs {Id} (slot : bool) (e : Id) xs := if slot then e::xs else xs.

Lemma arm_length {Name Id} (target : option Name) (names : list Name) (e : Id) xs :
  length xs = length names ->
  length (arm_inputs (arm_slot target) e xs) = length (arm_names target names).
Proof. intros Hlen. by destruct target; simpl; rewrite Hlen. Qed.

Lemma arm_distinct `{EqDecision Name} (target : option Name) names :
  NoDup names -> (arm_fresh target names = true <-> NoDup (arm_names target names)).
Proof.
  intros Hnames. destruct target; last done.
  rewrite /arm_fresh /arm_names bool_decide_eq_true NoDup_cons. naive_solver.
Qed.

Section Local.
  Context {W Id : Type}.
  Local Notation state := (W * option Id)%type.
  Local Notation result := (local_result Id Id Id).
  Variable slot : bool.
  Variable e : Id.
  Variable body : local_effect W Id Id Id.
  Variable run : list Id -> sequential_job state result.

  (* Clearing the first slot must also discard any value assigned to
     it by a nested manager. Both the result and all other slots survive. *)
  Definition arm_effect : local_effect W Id Id Id :=
    if slot then λ xs w out u, ∃ inner, body (e::xs) w inner u ∧ out = close_slots None inner
    else body.
  Definition arm_job :=
    if slot then λ xs, map_job (run (e::xs)) (close_slots None) else run.

  Lemma arm_layout : keeps_layout body -> keeps_layout arm_effect.
  Proof.
    intros Hlen. unfold arm_effect. destruct slot; last done.
    intros xs w r t (inner & Hrun & ->).
    change (length (write_back None inner.1).1 = length xs).
    by rewrite write_back_size (Hlen _ _ _ _ Hrun).
  Qed.

  Lemma arm_exact xs w :
    job_effect (run (arm_inputs slot e xs)) w None (body (arm_inputs slot e xs) w) local_pending ->
    job_effect (arm_job xs) w None (arm_effect xs w) local_pending.
  Proof.
    unfold arm_effect,arm_job,arm_inputs. destruct slot; last done.
    intros Hrun out σ. rewrite map_finishes. split.
    - intros (inner & H & ->). apply Hrun in H as (u & Hinner & ->).
      exists u. split; last done. by exists inner.
    - intros (u & (inner & H & ->) & ->). exists inner. split; last done.
      apply Hrun. by exists u.
  Qed.
End Local.
