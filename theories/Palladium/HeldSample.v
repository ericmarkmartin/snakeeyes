From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop Objects CheckGraph CallStack CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects Block FlowRuns
  PhaseRuns StoredRelease HeldCalls GetterHeap GetterProgram OperandProgram OperandOutcome
  OperandLayout OperandPair.

Local Open Scope nat_scope.

(* A list of choices for use, one per assignment. A failed call
   prevents all subsequent requests. The chooser remains dynamic
   even when the argument vectors happen to be equal. *)
Definition samples (choices : list bool) : list (Held.request nat) :=
  (λ b,(10,sample_args b)) <$> choices.
Definition sample_pins choices := remove_dups (2 :: Held.inputs (samples choices)).
Lemma samples_covered choices :
  covered_by (sample_pins choices) (2 :: Held.inputs (samples choices)).
Proof. intros x. by rewrite /sample_pins elem_of_remove_dups. Qed.

Lemma sample_pins_live choices w : Forall (live (access_heap w)) (sample_pins choices).
Proof.
  have Hinputs : Forall (live (access_heap w)) (Held.inputs (samples choices)).
  { induction choices as [|abort next IH]; first constructor.
    change (Forall (live (access_heap w)) ((10 :: sample_args abort) ++ Held.inputs (samples next))).
    apply Forall_app. split; last done. apply check_roots_exact. by destruct abort. }
  apply Forall_forall. intros x Hx. rewrite /sample_pins elem_of_remove_dups elem_of_cons in Hx.
  destruct Hx as [->|Hmember]; first by exists shadow_record. by eapply Forall_forall.
Qed.

Fixpoint sample_locals choices (saved : list nat) w : Held.answer nat nat * access_state :=
  match choices with
  | [] => ((saved,Returned 2),w)
  | b::more =>
      match sample_result b w with
      | Returned y => sample_locals more (y::saved) Replaced
      | Raised e => ((saved,Raised e),Replaced)
      end
  end.

Theorem samples_exact choices saved w out t :
  Held.execute operand_calls 2 (samples choices) saved w out t <->
    out = (sample_locals choices saved w).1 ∧ t = (sample_locals choices saved w).2.
Proof.
  induction choices as [|b more IH] in saved,w |- *; first done.
  change ((∃ r u, operand_calls 10 (sample_args b) w r u ∧
    match r with
    | Raised e => out = (saved,Raised e) ∧ t = u
    | Returned y => Held.execute operand_calls 2 (samples more) (y::saved) u out t
    end) <-> out = (sample_locals (b::more) saved w).1 ∧ t = (sample_locals (b::more) saved w).2).
  split.
  - intros (r & u & H & Hnext). apply (operand_sample b w) in H as [-> ->].
    cbn [sample_locals]. destruct (sample_result b w); [by apply IH|done].
  - intros H. exists (sample_result b w),Replaced. split; first by apply operand_sample.
    cbn [sample_locals] in H. destruct (sample_result b w); [by apply IH|done].
Qed.

(* Forget the saved local vector when observing the block's answer.
   Its target is a single job whose steps include the dispatch and
   completion of each invocation and the store between them. *)
Section Lexical.
  Context {V Frame Native C K : Type}.
  Variable p : procedures V nat nat Frame Native C K.
  Variable api : expression_runtime V nat.
  Variable abort : bool.
  Local Notation m := (stack_semantics p).
  Local Notation xs := (sample_args abort).
  Local Notation both := (samples [abort;abort]).
  Local Notation job := (Held.job p 2 both []).
  Hypothesis Hrun : ∀ v r t, call m 10 xs v r t <->
    flow_execution sample_source api no_bits xs v r t.

  Theorem twice_job v post :
    evaluate_block api Possible twice xs v post <->
      ∃ out u, job_finishes job (v,None) out (u,Held.status out) ∧
        post (tagged_exit ObjectValue out.2) u.
  Proof.
    rewrite (twice_execution _ _ _ Hrun).
    split.
    - intros (r & u & H & Hpost).
      apply (Held.forget (call m) 2 both []) in H as [ys Hexec].
      exists (ys,r),u. split; last done. apply Held.job_exact. by exists u.
    - intros ([ys r] & u & H & Hpost).
      apply Held.job_exact in H as (t & Hexec & [= ->]).
      exists r,t. split; last done. apply (Held.forget (call m) 2 both []). by exists ys.
  Qed.
End Lexical.
