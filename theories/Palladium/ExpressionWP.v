From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Execution SequentialWP
  Expression ExpressionMachine ExpressionOwnership ExpressionTyping.

Section Soundness.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !invGS Σ,
    !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Variable post : expression_result Id -> W -> Prop.
  Local Notation machine := (expression_sequence api table inputs).
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation token := (machine_token (W := W) (Id := Id) δ).
  Local Notation active := (active_roots table inputs).
  Local Notation caller := (input_roots table inputs).

  (* The final result or the pending exception is owned in addition
     to all original inputs, even if several roots alias one object. *)
  Definition expression_post (out : expression_result Id) :=
    (∃ after, token (after,pending out) ∗
      frame (result_roots out ++ caller) after (pending out) ∗ ⌜post out after⌝)%I.

  Local Notation run stack code :=
    (sequential_wp machine δ (Evaluating stack code) expression_post).

  Lemma wp_result v w :
    post (Returned v) w ->
    token (w,None) -∗ frame (active [v]) w None -∗ run [v] [].
  Proof.
    iIntros (Hpost) "Ht Hframe".
    iApply (sequential_lift machine δ _ (w,None) with "Ht").
    { do 2 eexists. apply ReturnStep. }
    iIntros (q τ Hstep) "Ht". inversion Hstep; subst.
    iModIntro. iApply (sequential_done machine δ). iExists w.
    iEval (rewrite /active_roots /= app_nil_r) in "Hframe". by iFrame.
  Qed.

  (* On success only the consumed operands die. On error every
     temporary dies, but a newly rooted exception survives. *)
  Lemma wp_instruction_later stack op code w :
    supports_expression γ heap policy (active stack) w
      (instruction_effect api table inputs op stack) -∗
    token (w,None) -∗ frame (active stack) w None -∗
    ▷ ((∀ v after, ⌜instruction_effect api table inputs op stack w (Returned v) after⌝ -∗
      token (after,None) -∗ frame (active (v :: drop (arity op) stack)) after None -∗
      run (v :: drop (arity op) stack) code) ∧
    (∀ e after, ⌜instruction_effect api table inputs op stack w (Raised e) after⌝ -∗
      ⌜post (Raised e) after⌝)) -∗ run stack (op :: code).
  Proof.
    iIntros "Hsupport Ht Hframe Hnext". iApply (sequential_update machine δ).
    iMod ("Hsupport" with "Hframe") as "[%Henabled Hafter]".
    iModIntro. iApply (sequential_lift_later machine δ _ (w,None) with "Ht").
    { destruct Henabled as (out & after & Ha). do 2 eexists. by apply InvokeStep. }
    iNext. iIntros (q τ Hstep) "Ht". apply invoke_step in Hstep as (out & after & Ha & -> & ->).
    iMod ("Hafter" $! out after with "[//]") as "Hframe".
    destruct out as [v|e].
    - have Hsplit : active stack =
        stack_roots (take (arity op) stack) ++ active (drop (arity op) stack).
      { by rewrite /active_roots app_assoc -stack_roots_app take_drop. }
      iEval (rewrite Hsplit) in "Hframe".
      iMod (release_temporaries γ heap policy (value_roots v) _ _ after None
        with "Hframe") as "Hframe".
      iModIntro. iDestruct "Hnext" as "[Hnext _]".
      iApply ("Hnext" $! v after with "[//] Ht [Hframe]").
      by rewrite /active_roots /= -app_assoc.
    - iMod (release_temporaries γ heap policy [e] (stack_roots stack) caller after (Some e)
        with "Hframe") as "Hframe".
      iModIntro. iDestruct "Hnext" as "[_ Hnext]".
      iApply (sequential_done machine δ). iExists after. iFrame.
      by iApply ("Hnext" $! e after).
  Qed.

  Lemma wp_instruction stack op code w :
    supports_expression γ heap policy (active stack) w
      (instruction_effect api table inputs op stack) -∗
    token (w,None) -∗ frame (active stack) w None -∗
    (∀ v after, ⌜instruction_effect api table inputs op stack w (Returned v) after⌝ -∗
      token (after,None) -∗ frame (active (v :: drop (arity op) stack)) after None -∗
      run (v :: drop (arity op) stack) code) ∧
    (∀ e after, ⌜instruction_effect api table inputs op stack w (Raised e) after⌝ -∗
      ⌜post (Raised e) after⌝) -∗ run stack (op :: code).
  Proof.
    iIntros "Hsupport Ht Hframe Hnext".
    iApply (wp_instruction_later with "Hsupport Ht Hframe"). by iNext.
  Qed.

  Theorem expression_typed_wp stack code w :
    expression_typed api table inputs γ heap policy post stack code w ->
    token (w,None) -∗ frame (active stack) w None -∗ run stack code.
  Proof.
    induction 1 as [v w Hpost|stack op code w Hsupport Hnext IH Hfailed].
    - by apply wp_result.
    - iIntros "Ht Hframe". iApply (wp_instruction with "[] Ht Hframe"); first by iApply Hsupport.
      iSplit.
      + iIntros (v after Ha). by iApply (IH v after Ha).
      + iIntros (e after Ha). iPureIntro. by apply Hfailed.
  Qed.
End Soundness.
