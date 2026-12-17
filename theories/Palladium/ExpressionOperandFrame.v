From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership RootList.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionOwnership
  ExpressionBoundary ExpressionTyping ExpressionLower ExpressionDepth.

(* An earlier operand stays rooted across a verified subexpression.
   The private policy can hide it from the subexpression's ledger.
   All aliases are counted, on exceptional and ordinary returns. *)
Section Roots.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation policy := (private_roots extra).
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation support := (supports_expression γ heap policy).

  Lemma frame_middle prefix earlier suffix w err :
    frame (prefix ++ earlier ++ suffix) w err ⊣⊢
      frame (prefix ++ suffix) w err ∗ list_roots γ earlier.
  Proof.
    iSplit.
    - iIntros "[H Hrefs]". iDestruct "H" as (rs) "[Hs He]".
      rewrite !list_roots_app. iDestruct "Hrefs" as "(Hp & Hmore & Hsuf)".
      iFrame "Hmore". iApply (recover_ledger with "Hs He [Hp Hsuf]").
      rewrite list_roots_app. by iFrame.
    - iIntros "[[H Hrefs] Hmore]". iDestruct "H" as (rs) "[Hs He]".
      iApply (recover_ledger with "Hs He [Hrefs Hmore]").
      rewrite !list_roots_app. iDestruct "Hrefs" as "[Hp Hsuf]". by iFrame.
  Qed.

  Lemma support_middle prefix earlier suffix w action :
    support (prefix ++ suffix) w action -∗ support (prefix ++ earlier ++ suffix) w action.
  Proof.
    iIntros "H Hframe". rewrite frame_middle.
    iDestruct "Hframe" as "[Hframe Hmore]". iMod ("H" with "Hframe") as "[$ Hrun]".
    iModIntro. iIntros (out after Hout). iMod ("Hrun" with "[//]") as "H".
    rewrite (app_assoc (result_roots out) prefix (earlier ++ suffix))
      (frame_middle (result_roots out ++ prefix) earlier suffix) -app_assoc.
    by iFrame.
  Qed.
End Roots.

Section Typed.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation typed := (expression_typed api table inputs γ heap (private_roots extra)).
  Local Notation run := (instruction_effect api table inputs).
  Variable post : expression_result Id -> W -> Prop.
  Variable earlier : list (datum Id).
  Variable suffix : list instruction.

  Definition continue_after (out : expression_result Id) t :=
    match out with
    | Returned v => typed post (v :: earlier) suffix t
    | Raised e => post (Raised e) t
    end.

  Lemma local_instruction op stack :
    arity op ≤ length stack -> run op (stack ++ earlier) = run op stack.
  Proof.
    intros Hdepth. rewrite /instruction_effect (take_app_le _ _ _ Hdepth).
    rewrite length_app. repeat case_decide; try lia; done.
  Qed.

  Theorem operand_frame pre stack code w :
    typed pre stack code w ->
    depth_after code (length stack) = Some 1 ->
    (∀ out after, pre out after -> continue_after out after) ->
    typed post (stack ++ earlier) (code ++ suffix) w.
  Proof.
    intros Htyped. induction Htyped as [v w Hv|stack op code w Hsup _ IH Herr].
    - intros _ Hpost. exact (Hpost _ _ Hv).
    - cbn [depth_after]. case_bool_decide as Hop; last done. intros Hdepth Hpost.
      have Hact := local_instruction op stack Hop. constructor.
      + rewrite Hact /active_roots stack_roots_app -app_assoc.
        iApply (support_middle with "[]"). iApply Hsup.
      + intros v t Hrun. rewrite Hact in Hrun. rewrite (drop_app_le _ _ _ Hop).
        apply (IH v t Hrun); last done. by rewrite /= length_drop.
      + intros e t Hrun. rewrite Hact in Hrun. exact (Hpost _ _ (Herr e t Hrun)).
  Qed.

  Corollary subexpression_frame `{EqDecision Name} (layout : layout Name) e code pre w :
    emit_expression layout e = Some code ->
    typed pre [] code w ->
    (∀ out after, pre out after -> continue_after out after) ->
    typed post earlier (code ++ suffix) w.
  Proof.
    intros Hcode Htyped Hpost. apply (operand_frame pre [] code w Htyped).
    - exact (expression_depth _ _ _ Hcode 0).
    - done.
  Qed.
End Typed.
