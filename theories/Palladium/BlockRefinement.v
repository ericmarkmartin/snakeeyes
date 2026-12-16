From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame ExpressionEffects
  ExpressionOwnership SortServices Block BlockCompiler BlockTyping BlockObservation BlockAtomic.

(* An implementation may make fewer choices. It must still be
   enabled and every result must have a resource transition. *)
Section Refinement.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Local Notation support := (supports_expression γ heap policy).

  Lemma supports_refinement held w source target :
    ((∃ r t, source w r t) -> ∃ r t, target w r t) ->
    (∀ r t, target w r t -> source w r t) ->
    support held w source -∗ support held w target.
  Proof.
    iIntros (Hen Hprojects) "Hsource H".
    iMod ("Hsource" with "H") as "[%Hsource Hnext]". iModIntro. iSplit.
    { iPureIntro. by apply Hen. }
    iIntros (r t Hrun). iApply "Hnext". by iPureIntro; apply Hprojects.
  Qed.

  Lemma supports_equivalent held w source target :
    (∀ r t, target w r t <-> source w r t) ->
    support held w source -∗ support held w target.
  Proof.
    intros Heq. apply supports_refinement.
    - intros (r & t & Hr). exists r, t. by apply Heq.
    - intros r t. by apply Heq.
  Qed.
End Refinement.

Section Source.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable b : local_block Name Id.
  Variable xs : list Id.
  Local Notation table := (body_pool (returning b)).
  Local Notation inputs := (body_inputs xs).

  Definition block_operation : effect W (datum Id) Id :=
    λ w r t, evaluate_block api Possible b xs w (λ v u, v = r ∧ u = t).

  (* Internal callers receive the actual representation, and need no
     additional constructor when consuming a scalar. *)
  Lemma supports_source_block γ heap policy w program post :
    lower_block b xs = Some program ->
    segments_typed api table γ heap policy AtomicCalls post program inputs w ->
    ⊢ supports_expression (Σ:=Σ) γ heap policy (input_roots table inputs) w block_operation.
  Proof.
    intros Hcode Htyped.
    iApply (supports_equivalent with "[]"); last by iApply supports_block.
    intros r t. apply (compile_block _ _ _ _ _ _ _ Hcode).
  Qed.
End Source.
