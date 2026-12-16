From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution OpenExecution.

(* An optimization point after evaluation of all operands. The key
   is the actual callable and the arguments, including duplicates,
   in the world delivered by the last argument. The guard itself is
   a pure computation. None retains the original dynamic selection. *)
Definition invocation_guard W Id Frame Native :=
  Id -> list Id -> W -> option (destination Frame Native).

Section Dispatch.
  Context {W Id E Frame Native A B C D : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable test : invocation_guard W Id Frame Native.
  Variable python : participant W Id E Frame A B.
  Variable native : participant W Id E (option Native) C D.

  Definition checked_dispatch f xs w :=
    default (choose f xs w) (test f xs w).

  Lemma invocation_miss f xs w :
    test f xs w = None -> checked_dispatch f xs w = choose f xs w.
  Proof. by rewrite /checked_dispatch; intros ->. Qed.

  Lemma invocation_hit f xs w key :
    test f xs w = Some key -> checked_dispatch f xs w = key.
  Proof. by rewrite /checked_dispatch; intros ->. Qed.

  Definition invoke_body (calls : positional W Id E) key : positional W Id E :=
    λ f xs w, local_body python native calls (start_mixed python native key f xs) (w,None).

  (* Prove agreement only on hits. In particular, no assumption is
     needed about a missing global, an exception evaluating an operand,
     or the behavior of this same identity in any other world. *)
  Definition invocation_evidence calls :=
    ∀ f xs w key, test f xs w = Some key ->
    ∀ out after, invoke_body calls key f xs w out after <->
      invoke_body calls (choose f xs w) f xs w out after.

  Lemma local_checked calls :
    invocation_evidence calls ->
    ∀ f xs w out after,
      local_dispatch checked_dispatch python native calls f xs w out after <->
      local_dispatch choose python native calls f xs w out after.
  Proof.
    intros H f xs w out after.
    change (invoke_body calls (checked_dispatch f xs w) f xs w out after <->
      invoke_body calls (choose f xs w) f xs w out after).
    rewrite /checked_dispatch. destruct (test f xs w) as [key|] eqn:Htest; last done.
    by apply (H _ _ _ _ Htest).
  Qed.

  Local Notation before := (stack_semantics (mixed choose python native)).
  Local Notation after := (stack_semantics (mixed checked_dispatch python native)).

  (* Induct over the finite calls of the source of each implication.
     The hypothesis interprets nested calls in its target. Agreement
     under the old implementation alone allows an optimization to
     introduce a divergent recursive call and lose a result. *)
  Theorem checked_refines :
    invocation_evidence (call before) ->
    ∀ f xs w r u, call after f xs w r u -> call before f xs w r u.
  Proof.
    intros H. apply call_induction. intros f xs w r u Hrun.
    apply completed_fixpoint. by apply (local_checked _ H).
  Qed.

  Theorem checked_complete :
    invocation_evidence (call after) ->
    ∀ f xs w r u, call before f xs w r u -> call after f xs w r u.
  Proof.
    intros H. apply call_induction. intros f xs w r u Hrun.
    apply completed_fixpoint. by apply (local_checked _ H).
  Qed.

  Corollary checked_exact :
    invocation_evidence (call before) ->
    invocation_evidence (call after) ->
    ∀ f xs w r u, call after f xs w r u <-> call before f xs w r u.
  Proof.
    intros Hold Hnew f xs w r u. split; [by apply checked_refines|by apply checked_complete].
  Qed.
End Dispatch.
