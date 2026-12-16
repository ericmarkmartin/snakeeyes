From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length.
From SnakeEyes.Iris Require Import Ownership Size.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionBoundary
  OperandSort SortServices Block BlockCompiler BlockCheck BlockTyping BlockRefinement
  ScalarClosure ScalarActivation.

Section Readiness.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable max : Z.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable c : scalar_closure Name Id.
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation policy := (private_roots extra).
  Local Notation body := (scalar_body c).
  Local Notation table := (body_pool (returning body)).
  Local Notation args x := (closure_inputs c x).
  Local Notation operation x := (block_operation api body (args x)).
  Local Notation action := (scalar_method api max c).
  Local Notation hold := (root γ).

  (* Supply services for each reached instruction and prove the
     scalar range separately. The latter may follow directly from
     the last operation, or a relation to earlier saved values. *)
  Definition scalar_ready x w :=
    Forall (live (heap w)) (closure_roots c) ∧
    (∃ program, analyze_block body (length (args x)) = Some (ScalarSort,program) ∧
      block_services api table γ heap policy AtomicCalls program (body_inputs (args x)) w) ∧
    (∀ r t, operation x w r t -> length_format max r).

  Lemma scalar_service x w :
    scalar_ready x w ->
    hold x -∗ runtime w None -∗
      ⌜∃ out after, action x w out after⌝ ∗
      (∀ out after, ⌜action x w out after⌝ ==∗ hold x ∗ runtime after (pending out)).
  Proof.
    intros (Hlive & (program & Hsort & Hsites) & Hrange).
    apply analyze_block_iff in Hsort as [Hcode Hchecked].
    have Htyped : segments_typed api table γ heap policy AtomicCalls
        (λ r _, length_format max r) program (body_inputs (args x)) w.
    { eapply check_segments_typed; [exact Hchecked|exact Hsites|].
      intros r t _ Hr. eapply Hrange. by apply (compile_block _ _ _ _ _ _ _ Hcode). }
    iPoseProof (supports_source_block api body (args x) γ heap policy w program _ Hcode Htyped)
      as "Hrun".
    iIntros "Hx Hw". iApply bi.persistent_and_sep_1. iSplit.
    - iApply bupd_elim.
      iMod (enter_scalar c γ heap extra x w Hlive with "Hx Hw") as "[_ Hframe]".
      iMod ("Hrun" with "Hframe") as "[%Hen _]". iModIntro. iPureIntro.
      destruct Hen as (r & t & Hr). destruct (proj1 (length_representation _ _)
        (Hrange r t Hr)) as [out ->].
      exists out, t. apply scalar_method_source. split; first by exists program. done.
    - iIntros (out after Hstep). apply scalar_method_source in Hstep as [_ Hstep].
      iMod (enter_scalar c γ heap extra x w Hlive with "Hx Hw") as "[Hcode Hframe]".
      iMod ("Hrun" with "Hframe") as "[_ Hresume]".
      iMod ("Hresume" $! (scalar_exit out) after with "[//]") as "Hframe".
      by iApply (leave_scalar with "Hcode Hframe").
  Qed.
End Readiness.
