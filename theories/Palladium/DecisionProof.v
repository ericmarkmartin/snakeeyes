From Stdlib Require Import Bool ZArith PeanoNat.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Binding Resources Typing Refinement Length Scope
  Analysis InferSound Decision DecisionTyping DecisionScope DecisionAnalysis.

(* Inspectors produce facts for their two continuations. Soundness
   requires a typed total query with matching names on each reachable
   branch. No proof is required of an impossible branch, although
   scope is checked there as well. *)
Section Verification.
  Context {W Slot F Label A : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Variable fault : Id.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation env := (environment Σ W Id).
  Local Notation post r := (observed (Σ := Σ) (W := W) (admits fault r)).
  Local Notation check := (decision_typed m ask γ δ heap extra).
  Variable inspect : Label -> nat -> A -> option (prediction A).
  Variable leaf : code F -> A -> option report.
  Variable valid : A -> env -> Prop.
  Variable locals registers : nat.
  Variable zs : list Z.

  Definition inspectors_correct :=
    ∀ test i a p Γ, i < locals -> valid a Γ -> inspect test i a = Some p ->
      ∃ x D, names Γ !! i = Some x ∧
        operation_typed γ δ heap extra (ask test) Γ x
          (decision_post D (possible p) (post (fails p))) ∧
        (∀ b changed, chosen p b = Some changed ->
          names (D b) = names Γ ∧ valid changed (D b)).

  Definition leaves_correct :=
    ∀ body a r Γ, check_scope locals registers body = true -> valid a Γ ->
      leaf body a = Some r -> typed_regs m γ δ heap extra Γ zs body (post r).

  Theorem decision_included :
    inspectors_correct -> leaves_correct ->
    ∀ tree a r Γ final, check_decision locals registers tree = true -> valid a Γ ->
      infer_decision inspect leaf tree a = Some r -> included r final ->
      check Γ zs tree (post final).
  Proof.
    intros Htest Hleaf tree. induction tree as [body|test i yes IHyes no IHno];
      intros a r Γ final Hscope Hvalid Hinfer Hle.
    - apply TypeLeaf. eapply weaken_inferred; [exact Hle|by eapply Hleaf].
    - simpl in Hscope, Hinfer. rewrite !andb_true_iff Nat.ltb_lt in Hscope.
      destruct Hscope as [[Hi Hyes] Hno].
      destruct (inspect test i a) as [p|] eqn:Hp; last discriminate.
      destruct (Htest _ _ _ _ _ Hi Hvalid Hp) as (x & D & Hx & Hquery & Henv).
      eapply TypeDecision with (D := D) (P := possible p); first exact Hx.
      + eapply operation_evidence; [exact Hquery|done|].
        intros w [b|e]; first done. iIntros "%Herr". destruct Herr as [Herror ->].
        iPureIntro. split; last done. apply Hle. by eapply (merged_exits p).
      + intros b [changed Hchanged]. exact (proj1 (Henv _ _ Hchanged)).
      + intros b [changed Hchanged]. destruct (Henv _ _ Hchanged) as [_ Hafter].
        destruct (selected_exit p b _ _ _ Hinfer) as (u & Hu & Hincl).
        have Hfinal := include_transitive _ _ _ Hincl Hle.
        destruct b; simpl in Hchanged, Hu; rewrite /analyze_exit Hchanged in Hu.
        * by eapply IHyes.
        * by eapply IHno.
  Qed.

  Corollary analyze_decision_sound tree a r Γ :
    inspectors_correct -> leaves_correct -> valid a Γ ->
    analyze_decision inspect leaf locals registers tree a = Some r ->
    check Γ zs tree (post r).
  Proof.
    intros Htest Hleaf Hvalid. rewrite /analyze_decision.
    destruct (check_decision _ _ _) eqn:Hscope; last discriminate. intros Hinfer.
    eapply decision_included; try eassumption. unfold included. by auto.
  Qed.
End Verification.
