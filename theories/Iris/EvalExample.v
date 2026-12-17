From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph FrameScopes
  Evaluation CacheProgram EvalProgram EvalSurface EvalScene EvalTrace.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase RegisteredReply
  PrivateReply Evaluation EvalInputs EvalExport EvalProgram EvalSurface Realization.

Local Ltac live_identity := first [done | apply check_live_exact; by vm_compute].
Lemma marker_live s : live pool (marker s).
Proof.
  rewrite /marker. destruct (selection s) as [x|]; last live_identity.
  destruct (Nat.eqb x replacement); live_identity.
Qed.

(* This proof covers arbitrary descriptors and service states,
   including invocations outside the expected traces. *)
Lemma safe : EvalProgram.supported EvalScene.services pool.
Proof.
  constructor.
  - intros x [k b r m es]. destruct k; try live_identity; destruct b; try live_identity;
      destruct r; live_identity.
  - intros [co g b a d c] [k t r m es]. destruct k; live_identity.
  - intros arg [k b r m es]. destruct k; live_identity.
  - intros a [k b r m es]. destruct k; first [live_identity|apply marker_live|destruct a; live_identity].
Qed.

Lemma rooted_inputs k : rooted pool (occurrences (EvalScene.input k)).
Proof.
  intros x. rewrite /occurrences /register /EvalScene.input /=.
  destruct k; rewrite !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton;
    intros H; repeat destruct H as [H|H]; subst x; live_identity.
Qed.

Section Contract.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (private_roots γ pool η).
  Local Notation api := (EvalSurface.logical EvalScene.services pool γ η).

  Theorem logical_ok sc :
    ⊢ eval_spec (EvalTrace.model sc) current (logical_input (root γ)) api.
  Proof. exact (EvalSurface.logical_ok EvalScene.services sc shape_of dictionary mapping pool γ η safe). Qed.

  Theorem can_run : realizable api.
  Proof. exact (EvalSurface.realize_logical EvalScene.services pool γ η). Qed.
End Contract.
