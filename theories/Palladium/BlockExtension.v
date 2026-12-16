From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants OpenExecution
  LocalProjection.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame FrameControl FrameSteps
  ExpressionProduct FrameExtension Block BlockControl BlockRuns.

Section Extension.
  Context {W Id S : Type}.
  Variable api : expression_runtime W Id.
  Local Notation low := (extend_expression S api).

  (* A store, a response and a nested call request leave the binding's
     private state alone. The nested computation itself can change it. *)
  Lemma block_step_product c w s err cmd u t :
    step_block low c ((w,s),err) cmd (u,t) <->
      step_block api c (w,err) cmd u ∧ t = s.
  Proof.
    destruct c as [[table inputs [stack code|[v|e]]] tail].
    - cbn [step_block fst]. split.
      + intros (act & Hmove & ->). apply frame_step_product in Hmove as [Hmove ->].
        split; last done. by exists act.
      + intros [(act & Hmove & ->) ->]. exists act. split; last done.
        by apply frame_step_product.
    - destruct tail as [rest|].
      + cbn [step_block]. split.
        * by intros [[= -> -> ->] ->].
        * by intros [[[= -> ->] ->] ->].
      + cbn [step_block responds]. split.
        * intros (out & Hout & [= -> -> ->] & ->). split; last done. by exists out.
        * intros [(out & Hout & [= -> ->] & ->) ->]. by exists out.
    - cbn [step_block responds]. split.
      + intros (out & Hout & [= -> -> ->] & ->). split; last done. by exists out.
      + intros [(out & Hout & [= -> ->] & ->) ->]. by exists out.
  Qed.

  Context `{EqDecision Name} {Frame : Type}.
  Variable bodies : Frame -> local_block Name Id.
  Variable calls : positional W Id Id.
  Variable valid : W * S -> Prop.
  Variable stable : S -> S -> Prop.
  Local Notation relation := (λ v t : W * S, stable v.2 t.2).
  Local Notation projected_calls := (projected fst valid relation calls).
  Local Notation high := (replace_calls api calls).
  Local Notation actual := (replace_calls low projected_calls).

  Theorem project_block key xs v r t :
    (∀ s, stable s s) ->
    (∀ s i t, stable s i -> stable i t -> stable s t) ->
    (∀ v t, valid v -> stable v.2 t.2 -> valid t) ->
    block_execution (bodies key) actual xs v r t -> valid v ->
    block_execution (bodies key) high xs v.1 r t.1 ∧ stable v.2 t.2.
  Proof.
    intros Hrefl Htrans Hvalid Hrun Hv.
    rewrite -(local_block_entry low bodies projected_calls key
      (code_identity (returning (bodies key)))) in Hrun.
    rewrite -(local_block_entry api bodies calls key
      (code_identity (returning (bodies key)))).
    refine (project_local fst valid relation calls Hvalid _ (block_participant low bodies)
      (block_participant api bodies) _ _ _ _ _ _ Hrun Hv).
    - intros x y z. exact (Htrans x.2 y.2 z.2).
    - by intros.
    - intros c [w s] err cmd [u z] _ Hmove.
      apply block_step_product in Hmove as [Hmove ->]; split; [done|apply Hrefl].
  Qed.
End Extension.
