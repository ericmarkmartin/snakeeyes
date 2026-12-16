From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionCompiler
  ExpressionProgress ExpressionRuns SegmentEffect Block BlockCompiler.

(* A required observation includes progress at every reached
   instruction. Knowing a postcondition on complete executions alone
   cannot justify replacing it by a required observation. *)
Section Prefix.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation run := (stack_return api table inputs).
  Implicit Types post target : expression_result Id -> W -> Prop.

  Lemma stack_strengthen code stack w post target :
    run Required code stack w post ->
    (∀ r t, run Possible code stack w (λ v u, v = r ∧ u = t) -> target r t) ->
    run Required code stack w target.
  Proof.
    induction code as [|op code IH] in stack,w |- *.
    - destruct stack as [|v [|u rest]]; try done. intros _ H. by apply H.
    - intros [Hen Hall] H. split; first done.
      intros [v|e] t Hstep.
      + apply (IH _ _ (Hall (Returned v) t Hstep)). intros r u Hr.
        apply H. by exists (Returned v), t.
      + apply H. by exists (Raised e), t.
  Qed.

  Lemma segment_strengthen code w post target :
    run Required code [] w post ->
    (∀ r t, segment_effect api table inputs code w r t -> target r t) ->
    run Required code [] w target.
  Proof.
    intros Hsafe Hnext. apply (stack_strengthen _ _ _ _ _ Hsafe).
    intros r t Hrun. apply segment_possible in Hrun as (v & u & Hv & -> & ->).
    by apply Hnext.
  Qed.

  Lemma segment_witness code w post :
    run Required code [] w post ->
    ∃ r t, segment_effect api table inputs code w r t ∧ post r t.
  Proof.
    rewrite segment_required -segment_possible.
    rewrite (stack_observation _ _ _ Possible code [] w (λ r σ, post r σ.1)).
    apply expression_witness.
  Qed.
End Prefix.

Section Completion.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Local Notation run := (run_segments api table).

  Definition block_effect program inputs : effect W (datum Id) Id :=
    λ w r t, run Possible program inputs w (λ out after, out = r ∧ after = t).

  Lemma block_possible program inputs w post :
    run Possible program inputs w post <->
      ∃ r t, block_effect program inputs w r t ∧ post r t.
  Proof.
    unfold block_effect. induction program as [code|code rest IH] in inputs,w |- *.
    - cbn [run_segments]. setoid_rewrite segment_possible. naive_solver.
    - cbn [run_segments]. setoid_rewrite segment_possible.
      split.
      + intros ([v|e] & t & Hv & Hrest).
        * apply IH in Hrest as (r & u & Hr & Hpost).
          exists r, u. split; last done. by exists (Returned v), t.
        * exists (Raised e), t. split; last done. by exists (Raised e), t.
      + intros (r & after & ([v|e] & t & Hv & Hrest) & Hpost).
        * exists (Returned v), t. split; first done. apply IH. by exists r, after.
        * destruct Hrest as [<- <-]. by exists (Raised e), t.
  Qed.

  Theorem block_witness program inputs w post :
    run Required program inputs w post ->
    ∃ r t, block_effect program inputs w r t ∧ post r t.
  Proof.
    rewrite -block_possible. induction program as [code|code rest IH] in inputs,w |- *;
      cbn [run_segments]; rewrite segment_possible; intros Hreq.
    - by apply segment_witness.
    - destruct (segment_witness _ _ _ _ _ _ Hreq) as ([v|e] & t & Hv & Hrest).
      + exists (Returned v), t. split; first done. by apply IH.
      + by exists (Raised e), t.
  Qed.
End Completion.
