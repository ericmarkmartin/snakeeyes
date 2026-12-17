From Stdlib Require Import PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Interop
  CallExecution NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame StackProgram TailService
  DescriptorPlan GetterHeap GetterModel GetterProgram GetterOutcome DoubleRead DoubleReadPlan
  DoubleReadRuns DoubleReadResults DoubleReadGuard.

Import Reads.

Module ReadProgram.
  (* A total evaluator specific to this closed graph and registry.
     Outside this profile the caller retains its relational contract. *)
  Definition pair (first : bool) f x n : program access_state nat nat := λ w,
    if Nat.eqb f 3 then
      match access_plan w tt [x;n] with
      | AnswerNow r => (r,w)
      | ForwardCall _ _ => (read_outcome false w,Replaced)
      end
    else if Nat.eqb f 22 then (Returned (if first then x else n),w)
    else (Raised 7,w).

  Definition both first picker reader x :=
    bind (pair first reader x 6) (λ a,
    bind (pair first reader x 6) (λ b, pair first picker a b)).

  Lemma pair_correct first f x n :
    implements (calls first f [x;n]) (pair first f x n).
  Proof.
    intros w. unfold pair.
    have Hsel := read_dispatch_pair f x n w.
    destruct (Nat.eqb f 3) eqn:Hf.
    - apply Nat.eqb_eq in Hf. subst f.
      destruct (access_plan w tt [x;n]) as [r|g xs] eqn:Hplan.
      + intros out t. rewrite read_service /fields /access_attrs -descriptor_action.
        rewrite /access_plan in Hplan. by rewrite Hplan.
      + apply accessor_forward in Hplan as [-> [-> _]]. apply read_slot_at.
    - destruct (Nat.eqb f 22) eqn:Hp.
      + apply Nat.eqb_eq in Hp. subst f. apply pick_run.
      + intros out t. rewrite /calls (call_selected (semantics first) _ _ _ _ Hsel).
        apply native_external_run.
  Qed.

  Theorem caller_correct first picker reader x :
    implements (calls first 24 [picker;reader;x]) (both first picker reader x).
  Proof.
    intros w r t. rewrite two_requests.
    apply (bind_ok _ (pair first reader x 6)); first apply pair_correct.
    intros a. apply bind_ok; first apply pair_correct. intros b. apply pair_correct.
  Qed.

  Corollary guarded_correct first picker reader x :
    implements (frame_execution (bodies first Both) (double_read_checked first)
      [picker;reader;x]) (both first picker reader x).
  Proof. intros w r t. rewrite -double_read_guarded. apply caller_correct. Qed.

  (* The second read succeeds, then an aliased service is invoked
     with the two values as receiver and name. Object 13 is not a
     string. A unary native function also rejects these arguments. *)
  Example picker_failure first :
    both first 3 3 2 (Installed false) = (Raised 7,Replaced) ∧
    both first 8 3 2 (Installed false) = (Raised 7,Replaced) ∧
    both first 3 8 2 (Installed false) = (Raised 7,Installed false).
  Proof. by vm_compute. Qed.
End ReadProgram.
