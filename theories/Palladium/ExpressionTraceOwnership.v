From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionMachine
  ExpressionRuns ExpressionProgress ExpressionOwnership ExpressionTyping.

(* A caller may use a complete frame execution as an abstract transition.
   Merely collecting terminating traces would hide a stuck alternative.
   Recover universal safety from the same resource derivation, then
   transfer ownership along whichever trace the caller actually sees. *)
Section Trace.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Variable post : expression_result Id -> W -> Prop.
  Local Notation language := (expression_machine api table inputs).
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation active := (active_roots table inputs).
  Local Notation caller := (input_roots table inputs).
  Local Notation typed := (expression_typed api table inputs γ heap policy post).
  Local Notation observation := (expression_observation api table inputs).
  Local Notation finish := (λ r (σ : machine_state W Id), σ.2 = pending r ∧ post r σ.1).

  Lemma resume_temporaries stack n v after :
    frame (value_roots v ++ active stack) after None ==∗
    frame (active (v :: drop n stack)) after None.
  Proof.
    have Hsplit : active stack = stack_roots (take n stack) ++ active (drop n stack).
    { by rewrite /active_roots app_assoc -stack_roots_app take_drop. }
    rewrite Hsplit. iIntros "H".
    iMod (release_temporaries γ heap policy (value_roots v) _ _ after None with "H") as "H".
    iModIntro. by rewrite /active_roots /= -app_assoc.
  Qed.

  Theorem typed_required stack code w :
    typed stack code w ->
    frame (active stack) w None -∗
    ⌜observation Required (Evaluating stack code) (w,None) finish⌝.
  Proof.
    induction 1 as [v w Hpost|stack op code w Hsupport Hnext IH Hfailed].
    - iIntros "_". iPureIntro. by apply expression_return.
    - iIntros "H". iApply bupd_elim.
      iMod (Hsupport with "H") as "[%Hen Hrun]". iModIntro.
      iApply (bi.pure_mono _ _ (proj2 (expression_invoke api table inputs Required stack op code w finish))).
      rewrite /observe_effect bi.pure_and. iSplit; first done.
      rewrite !bi.pure_forall.
      iIntros ([v|e] after Ha).
      + iApply bupd_elim. iMod ("Hrun" $! (Returned v) after with "[//]") as "H".
        iMod (resume_temporaries stack (arity op) v after with "H") as "H".
        iModIntro. by iApply (IH v after Ha).
      + iPureIntro. split; [done|by apply Hfailed].
  Qed.

  Theorem typed_replay stack code w out after :
    typed stack code w ->
    observation Possible (Evaluating stack code) (w,None)
      (λ r σ, r = out ∧ σ = (after,pending out)) ->
    frame (active stack) w None ==∗
    frame (result_roots out ++ caller) after (pending out) ∗ ⌜post out after⌝.
  Proof.
    induction 1 as [v w Hpost|stack op code w Hsupport Hnext IH Hfailed].
    - rewrite expression_return. intros [<- [= <-]]. iIntros "H".
      iModIntro. iEval (rewrite /active_roots /= app_nil_r) in "H". by iFrame.
    - rewrite expression_invoke. intros ([v|e] & mid & Ha & Hrest); iIntros "H";
        iMod (Hsupport with "H") as "[_ Hrun]".
      + iMod ("Hrun" $! (Returned v) mid with "[//]") as "H".
        iMod (resume_temporaries stack (arity op) v mid with "H") as "H".
        by iApply (IH v mid Ha Hrest).
      + destruct Hrest as [<- [= <-]].
        iMod ("Hrun" $! (Raised e) mid with "[//]") as "H".
        iMod (release_temporaries γ heap policy [e] (stack_roots stack) caller mid (Some e)
          with "H") as "H".
        iModIntro. iFrame. iPureIntro. by apply Hfailed.
  Qed.
End Trace.
