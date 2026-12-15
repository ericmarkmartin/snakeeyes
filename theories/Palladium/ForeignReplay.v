From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language ReturnTrace FrameLink FrameExecution UpdateTrace
  ErrorMapping ForeignMeasurement RetryOnce RetryPop Replay.

(* Specialize the foreign binding to a second attempt. In this profile
   clearing the pending error can change the binding's private state but
   preserves the world seen by Palladium. Changes caused by the failed
   update itself are visible to the second attempt. *)
Section Retry.
  Context {W Id E Slot : Type}.
  Variable identify : W -> E -> Id.
  Variable limit : Z.
  Variable lookup : W -> Id -> option Slot.
  Variable missing : Id -> W -> E -> W -> Prop.
  Variable invoke : Slot -> Id -> effect W (length_value limit) E.
  Variable change : Z -> Id -> effect W unit E.
  Variable payload : Z -> Id -> effect W Id E.
  Variable exception : W -> Id -> Prop.
  Variable release : Id -> option E -> W -> W -> Prop.
  Variable n : Z.
  Variable x : Id.
  Variable w : W.
  Local Notation read := (payload n x).
  Local Notation update := (λ _ : Id, change n x).
  Local Notation measure := (length_call limit lookup missing invoke).
  Local Notation active :=
    (foreign_model identify limit lookup missing invoke change payload exception).
  Local Notation first :=
    (retry_once (update_result read update) (λ _ before fresh, fresh = before)).
  Local Notation schedule := (replay_trace read update w).
  Local Notation trace := (release_after limit lookup missing invoke release schedule).
  Local Notation body := (Running [x] (retry_pop n)).
  Hypothesis Hhit : ∀ e mid, read w (Raised e) mid -> False.

  Definition replay_measurement count out after :=
    linked_run active (Callee body (ReturnLength 0)) (inl ((w,None),None))
      count out (after,pending_error out).

  Lemma foreign_replay k out after :
    object_steps active body w None k out after <->
    ∃ original, out = identify_result identify after original ∧ schedule k original after.
  Proof.
    rewrite replay_steps; first by apply identify_replay.
    intros e mid (err & _ & Hread). by eapply Hhit.
  Qed.

  Theorem replay_measure_exact out after :
    chain first (λ y, cleanup release y (measure y)) w out after <->
    ∃ count observed, trace count out observed after.
  Proof.
    apply measured_schedule. by apply replay_exact.
  Qed.

  Theorem observe_replay count out observed after :
    trace count out observed after ->
    replay_measurement count (length_result (identify_result identify observed out)) observed.
  Proof.
    apply observe_schedule. intros steps r mid Hrun. apply foreign_replay. by exists r.
  Qed.

  Theorem realize_replay count result observed :
    (∀ y mid out, measure y mid out observed ->
       ∃ after, release y (Effects.pending out) observed after) ->
    replay_measurement count result observed <->
    ∃ out after, result = length_result (identify_result identify observed out) ∧
      trace count out observed after.
  Proof.
    intros Hrelease. split.
    - apply realize_schedule; last done. intros steps r mid. by apply foreign_replay.
    - intros (out & after & -> & Htrace). by eapply observe_replay.
  Qed.
End Retry.
