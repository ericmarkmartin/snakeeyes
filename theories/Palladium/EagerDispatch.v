From Stdlib Require Import PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution
  Lookup BuiltinGetattr.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameMember ParticipantSum
  DescriptorPlan DescriptorLower GetattrService GetattrRuns GetattrContract
  GetattrGuard CallAgreement GetterHeap GetterModel GetterProgram DoubleRead EagerProgram EagerPaths.

Import Eager.

Definition eager_pair_member kind :=
  nested_member (left_member access_service builtin)
    (nested_member (right_member (frames kind) services)
      (python_member dispatch (host kind) access_native)).
Definition eager_builtin_member kind :=
  nested_member (right_member access_service builtin)
    (nested_member (right_member (frames kind) services)
      (python_member dispatch (host kind) access_native)).

Lemma eager_pair kind x n w r t :
  calls kind (reader w) [x;n] w r t <-> get (lookup kind) Attribute x n w r t.
Proof.
  by apply (descriptor_entry access_model 7 15 (stack kind) (eager_pair_member kind)).
Qed.

(* The same entry point handles pairs, triples and malformed calls.
   Its lookup issues an actual request to the descriptor service. *)
Theorem eager_getattr kind args w r t :
  calls kind 10 args w r t <-> builtin_getattr (lookup kind) arity args w r t.
Proof.
  by apply (getattr_call (lookup kind) reader arity (stack kind) (eager_builtin_member kind)
    (eager_pair kind) (λ _ _, eq_refl)).
Qed.

Theorem eager_summary kind read x n make w r t :
  calls kind 24 [read;x;n;make] w r t <->
    eager_action (calls kind) read x n make w r t.
Proof.
  by apply (eager_requests (api kind) (host kind) (left_member (frames kind) services)
    dispatch access_native).
Qed.

(* The invocation-time guard for a known string and a pair can
   now be justified by the service implementing every arity. The
   outer triple still goes through the original dispatcher. *)
Definition known_attr (_ : access_state) (f : nat) := Nat.eqb f 10.
Definition eager_view kind := with_lookup (active kind) (pair kind).
Definition eager_checked kind := Getattr.specialize access_strings known_attr (eager_view kind).

Lemma eager_evidence kind :
  Getattr.evidence access_strings known_attr (eager_view kind) (lookup kind) arity.
Proof.
  constructor; last done.
  intros w f Hf. apply Nat.eqb_eq in Hf. subst f. intros. apply eager_getattr.
Qed.

Theorem eager_guarded kind read x n make w r t :
  calls kind 24 [read;x;n;make] w r t <->
  frame_execution (bodies Reads.Both) (eager_checked kind) [read;x;n;make] w r t.
Proof.
  have Hcode := checked Reads.Both [read;x;n;make] eq_refl.
  have Hsel : dispatch 24 [read;x;n;make] w = PythonFrame (inl Reads.Both) by done.
  rewrite /calls (call_selected (semantics kind) _ _ _ _ Hsel)
    (executed_frame_member (api kind) bodies (host kind) (left_member (frames kind) services)
      dispatch access_native Reads.Both).
  rewrite (call_frame_iff (eager_view kind)
    (Getattr.dispatch access_strings known_attr (eager_view kind))
    (λ f xs v out u, Getattr.same_call _ _ _ _ _ f xs v out u (eager_evidence kind)))
    !(frame_execution_source _ _ _ _ _ _ _ Hcode).
  done.
Qed.
