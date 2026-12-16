From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionRename ExpressionFrame Normalize NormalizeState NormalizeEval
  Flow FlowCompiler FlowCheck FlowRuns Conditional ConditionalPlan ConditionalSlots ConditionalTruth.

Section Correctness.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable truth : Id -> effect W bool Id.
  Variable boolean : Id -> option bool.
  Variable table : pools Id.
  Variable slot : nat.
  Hypothesis installed : supplies_truth api truth boolean table slot.

  Theorem generate_correct mode (locals : list (Name * datum Id)) e n before :
    embedded locals before ->
    implements_generator api boolean table mode (generate slot e)
      (evaluate_term api truth table locals mode e) stored n before.
  Proof.
    revert n before.
    induction e as [s|t x y IHt IHx IHy|b x y IHx IHy|x key IHx IHkey|f args IHf IHargs|x IH|x IH]
      using Conditional.term_induction;
      intros n before Henv; cbn [generate evaluate_term].
    - apply save_correct. by apply evaluate_renamed.
    - eapply emit_then_correct; first by apply IHt.
      intros i m mid v Hg Hv. apply decision_correct; [done|done| |].
      + apply IHx. by eapply grows_embedded.
      + apply IHy. by eapply grows_embedded.
    - eapply emit_then_correct; first by apply IHx.
      intros i m mid v Hg Hv. apply guard_correct; [done|done|].
      apply IHy. by eapply grows_embedded.
    - eapply emit_then_correct; first by apply IHx.
      intros i m mid v Hg Hv. eapply emit_then_correct.
      + apply IHkey. by eapply grows_embedded.
      + intros j a after key' Hmore Hkey. apply save_correct. intros w k fail.
        cbn [evaluate]. unfold followed.
        rewrite (read_stored _ _ _ _ _ _ _ _ _ _ (grows_stored _ _ _ _ _ _ Hmore Hv)).
        by rewrite (read_stored _ _ _ _ _ _ _ _ _ _ Hkey).
    - eapply emit_then_correct; first by apply IHf.
      intros i m mid fv Hg Hf. eapply emit_then_correct.
      + apply emit_many_correct. rewrite Forall_forall in IHargs. rewrite Forall_forall.
        intros arg Ha a next Hmore. apply (IHargs arg Ha).
        eapply grows_embedded; first exact Hmore. by eapply grows_embedded.
      + intros js a after vs Hmore Hvs. apply save_correct. intros w k fail.
        cbn [evaluate]. unfold followed.
        rewrite (read_stored _ _ _ _ _ _ _ _ _ _ (grows_stored _ _ _ _ _ _ Hmore Hf)).
        by rewrite (read_stored_all _ _ _ _ _ _ _ _ _ _ Hvs).
    - eapply emit_then_correct; first by apply IH. intros i m mid v Hg Hv.
      apply save_correct. intros w k fail. cbn [evaluate]. unfold followed.
      by rewrite (read_stored _ _ _ _ _ _ _ _ _ _ Hv).
    - eapply emit_then_correct; first by apply IH. intros i m mid v Hg Hv.
      apply save_correct. intros w k fail. cbn [evaluate]. unfold followed.
      by rewrite (read_stored _ _ _ _ _ _ _ _ _ _ Hv).
  Qed.

  Variable code : Id.
  Variable params : list Name.
  Variable e : Conditional.term Name.
  Local Notation program := (generate_routine slot code params table e).
  Local Notation original mode xs := (return_term api truth table (zip params (body_inputs xs)) mode e).

  Theorem generated_source mode xs w post :
    evaluate_routine api boolean mode program xs w post <-> original mode xs w post.
  Proof.
    unfold evaluate_routine, return_term.
    apply (generate_correct mode _ e 0 _ (embedded_zip params (body_inputs xs))).
    intros i m after v u _ Hv.
    exact (read_stored api table mode _ _ _ _ u
      (λ x, post (Returned x)) (λ err, post (Raised err)) Hv).
  Qed.

  Theorem generated_machine mode xs path w post :
    lower_routine program xs = Some path ->
    (run_routes api boolean table mode path (body_inputs xs) w post <-> original mode xs w post).
  Proof.
    intros H. rewrite -generated_source. symmetry. by apply compile_routine.
  Qed.

  Theorem checked_term xs path w r after :
    object_flow program (length xs) = Some path ->
    (flow_execution program api boolean xs w r after <->
      original Possible xs w (λ out t, out = tagged_exit ObjectValue r ∧ t = after)).
  Proof.
    intros [H _]%object_flow_iff. unfold flow_execution. rewrite generated_source.
    split; [by intros [_ ?]|intros; split; [by exists path|done]].
  Qed.
End Correctness.
