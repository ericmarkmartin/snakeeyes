From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution OpenExecution.
From SnakeEyes.Palladium Require Import ParticipantSum MemberRuns.

(* The original registry has Python frames and one service participant.
   Preserve the service and free its registration space for a new backend.
   A replacement is selected by the identity of the resolved frame, not
   the source spelling of a global or an attribute. *)
Section Registry.
  Context {W Id Frame Service Native : Type}.
  Variable select_old : Id -> list Id -> W -> destination Frame Service.
  Variable replace : Frame -> option Native.

  Definition register_service f xs w : destination (Frame + option Service) Native :=
    match select_old f xs w with
    | PythonFrame k =>
        match replace k with
        | Some name => NativeEntry name
        | None => PythonFrame (inl k)
        end
    | NativeEntry tag => PythonFrame (inr (Some tag))
    | OtherEntry => OtherEntry
    end.

  Lemma registered_frame f xs w k :
    register_service f xs w = PythonFrame (inl k) <->
    select_old f xs w = PythonFrame k ∧ replace k = None.
  Proof.
    unfold register_service. destruct (select_old f xs w) as [l|tag|]; try naive_solver.
    destruct (replace l) eqn:Hl; naive_solver.
  Qed.

  Lemma registered_adapter f xs w tag :
    register_service f xs w = PythonFrame (inr (Some tag)) <->
    select_old f xs w = NativeEntry tag.
  Proof.
    unfold register_service. destruct (select_old f xs w) as [l|j|]; try naive_solver.
    destruct (replace l); naive_solver.
  Qed.

  Lemma registered_extension f xs w name :
    register_service f xs w = NativeEntry name <->
    ∃ k, select_old f xs w = PythonFrame k ∧ replace k = Some name.
  Proof.
    unfold register_service. destruct (select_old f xs w) as [k|tag|]; try naive_solver.
    destruct (replace k) eqn:Hk; naive_solver.
  Qed.

  Context {E A B C D G H : Type}.
  Variable frames : participant W Id E Frame A B.
  Variable adapter : participant W Id E (option Service) C D.
  Variable native : participant W Id E (option Native) G H.
  Local Notation host := (participant_sum frames adapter).
  Local Notation original := (stack_semantics (mixed select_old frames adapter)).
  Local Notation target := (stack_semantics (mixed register_service host native)).

  Hypothesis replacement : ∀ calls key name f xs w out u,
    select_old f xs w = PythonFrame key -> replace key = Some name ->
    (local_entry native calls (Some name) f xs w out u <->
     local_entry frames calls key f xs w out u).
  Hypothesis fallback : ∀ calls f xs w out u,
    select_old f xs w = OtherEntry ->
    (local_entry native calls None f xs w out u <->
     local_entry adapter calls None f xs w out u).

  Lemma registered_dispatch calls f xs w out u :
    local_dispatch register_service host native calls f xs w out u <->
    local_dispatch select_old frames adapter calls f xs w out u.
  Proof.
    unfold local_dispatch, register_service.
    destruct (select_old f xs w) as [key|tag|] eqn:Hsel.
    - destruct (replace key) as [name|] eqn:Hkey.
      + exact (replacement calls key name f xs w out u Hsel Hkey).
      + apply (member_entry (left_member frames adapter) calls key).
    - apply (member_entry (right_member frames adapter) calls (Some tag)).
    - by apply fallback.
  Qed.

  (* Equality of completed executions, at arbitrary nesting depth.
     Progress and ownership still require proofs for the new entries. *)
  Theorem registered_calls f xs w out u :
    call target f xs w out u <-> call original f xs w out u.
  Proof.
    split.
    - refine (call_induction register_service host native (call original) _ f xs w out u).
      intros g ys t r last Hrun. apply completed_fixpoint. by apply registered_dispatch.
    - refine (call_induction select_old frames adapter (call target) _ f xs w out u).
      intros g ys t r last Hrun. apply completed_fixpoint. by apply registered_dispatch.
  Qed.
End Registry.
