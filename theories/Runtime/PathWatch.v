From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result ParseUnits UnitProgram CleanupTrace PathConversion
  PathGraph PathCases PathTuple PathSchedule.

Definition mode_of (raw : bool) := if raw then BytesResult else StringResult.
Definition arguments := [receiver;receiver;nul_text].
Definition steps := [Wrote escaped_bytes true;Wrote new_text true;FailedAt None].
Definition failed raw := refused (next (PathCases.finished BytesPath (mode_of raw))).

(* The first receiver either returns bytes directly or returns the
   surrogateescaped spelling. The second call sees the replacement.
   The zero check fails after both outputs have been installed. *)
Lemma scan_failure raw trace out after :
  scan units directions arguments (start (mode_of raw)) trace out after ->
  trace = steps /\ out = Raised value_error /\ after = failed raw.
Proof.
  intros H. apply (recorded units visit visit_ok) in H.
  have Heq : collect visit directions arguments (start (mode_of raw)) =
    (steps,Raised value_error,failed raw) by destruct raw; vm_compute.
  rewrite Heq in H. by injection H.
Qed.

Section Snapshots.
  Context {L : Type}.
  Variables p q r : L.
  Variables a b c : option nat.
  Definition addresses := [p;q;r].
  Definition destinations := [(BytesPath,p,a);(TextPath,q,b);(TextPath,r,c)].
  Definition first := [Some escaped_bytes;Some new_text;c].
  Definition second := [None;Some new_text;c].
  Definition last := [None;None;c].
  Local Notation event := (observation scene nat nat L).
  Definition first_step raw := free escaped_bytes (Some value_error) (failed raw).
  Definition readings raw : list event :=
    [Observe p escaped_bytes (first_step raw) (Some value_error) first;
     Observe q new_text (final Rollback (mode_of raw)) (Some value_error) second].

  Lemma ready_queue : ready addresses destinations steps 0 first.
  Proof. repeat split. Qed.

  Theorem replay_queue raw (past : list event) :
    replay free destinations steps value_error 0 (View (failed raw) first past) =
    View (final Rollback (mode_of raw)) last (past ++ readings raw).
  Proof. destruct raw; cbn [replay steps destinations]; unfold record;
    cbn [CleanupTrace.history]; by rewrite -app_assoc. Qed.

  Lemma releases raw after :
    reclaim units directions steps value_error (failed raw) after <->
    after = final Rollback (mode_of raw).
  Proof.
    have H := replay_exact free units (λ _ _ _ _ _, iff_refl _)
      directions destinations steps value_error 0 (View (failed raw) first []) after eq_refl eq_refl.
    by rewrite replay_queue in H.
  Qed.
End Snapshots.
