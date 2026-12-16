From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame
  FrameSteps SortCheck ServiceUse ServicePass FutureFrame.

Section Frame.
  Context {Id : Type}.
  Variable allow : service_use Id -> bool.

  Definition installed_body `{EqDecision Name} (body : expression_body Name Id) xs :=
    match service_plan body xs with
    | Some (_,uses) => forallb allow uses
    | None => false
    end.

  Lemma enabled_forall uses :
    forallb allow uses = true <-> Forall (λ s, allow s = true) uses.
  Proof.
    induction uses as [|u us IH]; first by split; [constructor|].
    by rewrite /= Bool.andb_true_iff IH Forall_cons.
  Qed.

  Lemma installed_iff `{EqDecision Name} (body : expression_body Name Id) xs :
    installed_body body xs = true <->
    ∃ code, analyze_frame body (length xs) = Some code ∧
      serviced allow (body_pool body) (body_inputs xs) [] code.
  Proof.
    unfold installed_body. split.
    - destruct (service_plan body xs) as [[code uses]|] eqn:H; last done.
      apply service_plan_iff in H as [Hcheck Hscan]. intros Hall.
      exists code. split; first done. exists [], uses. rewrite enabled_forall in Hall. split; [constructor|done].
    - intros (code & Hcheck & known & uses & Hstack & Hscan & Hall).
      inversion Hstack; subst known.
      rewrite (proj2 (service_plan_iff _ _ _ _) (conj Hcheck Hscan)).
      by rewrite enabled_forall.
  Qed.

  (* The static pass does not assume anything about nested results.
     It precomputes enough requests for every possible resumption. *)
  Lemma serviced_path {W : Type} (api : expression_runtime W Id) calls table inputs stack code w :
    serviced allow table inputs stack code ->
    path_services api (restrict_runtime allow api) calls table inputs stack code w.
  Proof.
    induction code as [|op code IH] in stack,w |- *; first done.
    intros H. split.
    - intros _. symmetry. by eapply restricted_instruction.
    - intros y t Hr. apply IH. eapply serviced_next; first exact H.
      by eapply serviced_step.
  Qed.
End Frame.
