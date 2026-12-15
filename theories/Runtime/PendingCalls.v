From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
Import ListNotations.

(* CPython 3.13 uses distinct capacities and per-pass budgets for
   interpreter-internal requests and public, main-thread requests. *)
Definition public_capacity := 32%nat.
Definition interpreter_capacity := 300%nat.
Definition interpreter_budget := 100%nat.

Definition offer {C : Type} (limit : nat) (q : list C) (call : C)
    (ok : bool) (after : list C) :=
  if Nat.ltb (length q) limit then ok = true /\ after = q ++ [call]
  else ok = false /\ after = q.

Lemma full_rejected {C} limit (q : list C) call ok after :
  length q = limit -> offer limit q call ok after -> ok = false /\ after = q.
Proof. intros <-. by rewrite /offer Nat.ltb_irrefl. Qed.

Lemma offer_room {C} limit (q : list C) call ok after :
  (length q < limit)%nat -> offer limit q call ok after ->
  ok = true /\ after = q ++ [call] /\ (length after <= limit)%nat.
Proof.
  intros Hroom. rewrite /offer (proj2 (Nat.ltb_lt _ _) Hroom).
  intros [-> ->]. split; first done. split; first done. rewrite length_app /=. lia.
Qed.

(* Snapshots are taken at the queue's decision points. The executing
   callback sees its item removed. Reentrant and concurrent producers
   can append while the callback runs, including a failing callback. *)
Record queue_model (W C E : Type) := QueueModel {
  initial_queue : W -> list C -> Prop;
  final_queue : W -> list C -> Prop;
  invoke_pending : C -> effect W unit E
}.
Arguments QueueModel {W C E} _ _ _.
Arguments initial_queue {W C E} _.
Arguments final_queue {W C E} _.
Arguments invoke_pending {W C E} _.

Section Batches.
  Context {W C E : Type}.
  Variable queue : queue_model W C E.
  Variable limit : nat.
  Implicit Types (q rest added trace : list C) (w mid after : W) (call : C) (budget : nat).

  Inductive batch : nat -> list C -> W -> list C -> api_result unit E -> W -> list C -> Prop :=
    | BudgetDone q w : batch 0 q w [] (Returned tt) w q
    | QueueEmpty budget w : batch (S budget) [] w [] (Returned tt) w []
    | CallbackError budget call q w e after added :
        invoke_pending queue call w (Raised e) after ->
        (length (q ++ added) <= limit)%nat ->
        batch (S budget) (call :: q) w [call] (Raised e) after (q ++ added)
    | CallbackOk budget call q w mid added trace out after rest :
        invoke_pending queue call w (Returned tt) mid ->
        (length (q ++ added) <= limit)%nat ->
        batch budget (q ++ added) mid trace out after rest ->
        batch (S budget) (call :: q) w (call :: trace) out after rest.

  Definition pass budget : effect W unit E := λ w out after,
    exists q trace rest, initial_queue queue w q /\ (length q <= limit)%nat /\
      batch budget q w trace out after rest /\ final_queue queue after rest.

  Lemma batch_bounded budget q w trace out after rest :
    batch budget q w trace out after rest ->
    (length trace <= budget)%nat /\
    (length q <= limit -> length rest <= limit)%nat.
  Proof. induction 1; simpl in *; lia. Qed.

  Lemma fifo budget q w trace out after rest :
    batch budget q w trace out after rest ->
    exists added, q ++ added = trace ++ rest.
  Proof.
    induction 1 as [q w|budget w|budget call q w e after added Hcall Hbound|
      budget call q w mid added trace out after rest Hcall Hbound Hstep IH].
    - exists []. by rewrite app_nil_r.
    - by exists [].
    - by exists added.
    - destruct IH as [more Hmore]. exists (added ++ more). simpl.
      by rewrite app_assoc Hmore.
  Qed.

  Lemma success_leftover budget q w trace after rest :
    batch budget q w trace (Returned tt) after rest ->
    rest <> [] -> length trace = budget.
  Proof.
    intros Hstep. remember (Returned tt : api_result unit E) as out.
    induction Hstep; simpl; intros Hne; try done. by f_equal; apply IHHstep.
  Qed.

  Lemma stop_on_failure budget call q w trace e after rest :
    (forall x mid, ~ invoke_pending queue call w (Returned x) mid) ->
    batch (S budget) (call :: q) w trace (Raised e) after rest ->
    trace = [call] /\ invoke_pending queue call w (Raised e) after /\
      exists added, rest = q ++ added.
  Proof.
    intros Hfails Hstep. inversion Hstep; subst; [eauto|].
    exfalso. by eapply Hfails.
  Qed.

  Lemma enqueue_during_last call next w after :
    (0 < limit)%nat -> invoke_pending queue call w (Returned tt) after ->
    batch 1 [call] w [call] (Returned tt) after [next].
  Proof.
    intros Hroom Hcall. eapply CallbackOk with (added:=[next]); [done|simpl; lia|constructor].
  Qed.
End Batches.

Record pending_model (W F A Internal E : Type) := PendingModel {
  attached : W -> Prop;
  main_thread : W -> bool;
  check_signals : effect W unit E;
  handling : W -> bool;
  begin_handling : W -> W -> Prop;
  end_handling : option E -> W -> W -> Prop;
  interpreter_calls : queue_model W Internal E;
  public_calls : queue_model W (F * A) E
}.
Arguments PendingModel {W F A Internal E} _ _ _ _ _ _ _ _.
Arguments attached {W F A Internal E} _.
Arguments main_thread {W F A Internal E} _.
Arguments check_signals {W F A Internal E} _.
Arguments handling {W F A Internal E} _.
Arguments begin_handling {W F A Internal E} _.
Arguments end_handling {W F A Internal E} _.
Arguments interpreter_calls {W F A Internal E} _.
Arguments public_calls {W F A Internal E} _.

Section Dispatch.
  Context {W F A Internal E : Type}.
  Variable model : pending_model W F A Internal E.

  Definition internal_pass := pass (interpreter_calls model) interpreter_capacity interpreter_budget.
  Definition callback_ready w :=
    attached model w /\ main_thread model w = true /\ handling model w = true.

  Definition public_queue : queue_model W (F * A) E :=
    QueueModel (initial_queue (public_calls model)) (final_queue (public_calls model))
      (λ call w out after, callback_ready w /\
         invoke_pending (public_calls model) call w out after /\ callback_ready after).
  Definition public_pass := pass public_queue public_capacity public_capacity.

  Definition guarded : effect W unit E := λ w out after,
    if handling model w then succeed tt w out after
    else exists active mid, begin_handling model w active /\ handling model active = true /\
      chain internal_pass (λ _, public_pass) active out mid /\
      end_handling model (pending out) mid after /\ handling model after = false.

  Definition make_pending : effect W unit E := λ w out after,
    if main_thread model w then chain (check_signals model) (λ _, guarded) w out after
    else succeed tt w out after.

  Lemma off_main w out after :
    main_thread model w = false -> make_pending w out after -> out = Returned tt /\ after = w.
  Proof. intros Hoff. by rewrite /make_pending Hoff. Qed.

  Lemma recursive_guard w out after :
    handling model w = true -> guarded w out after -> out = Returned tt /\ after = w.
  Proof. intros Hbusy. by rewrite /guarded Hbusy. Qed.

  Lemma signal_before_guard w e after :
    main_thread model w = true -> check_signals model w (Raised e) after ->
    make_pending w (Raised e) after.
  Proof. intros Hmain Herr. rewrite /make_pending Hmain chain_raised. by left. Qed.

  Lemma internal_before_public w e after :
    chain internal_pass (λ _, public_pass) w (Raised e) after ->
    internal_pass w (Raised e) after \/
      exists mid, internal_pass w (Returned tt) mid /\ public_pass mid (Raised e) after.
  Proof. rewrite chain_raised. intros [H|([] & mid & Hfirst & Hlast)]; eauto. Qed.
End Dispatch.
