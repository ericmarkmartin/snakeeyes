From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Lockstep TokenAdequacy SequentialWP
  Expression ExpressionMachine ExpressionEffects ExpressionFrame.

Section Cleanup.
  Context {T V S : Type}.
  Variable m : sequential T V S.
  Context `{!invGS Σ, !ghost_varG Σ S}.
  Variable δ : gname.
  Local Notation lang := (sequential_language m).
  Local Instance cleanup_iris : irisGS lang Σ := sequential_iris m δ.

  (* Ghost roots held by the callee can be released before returning
     to the caller. The update cannot perform another program step. *)
  Lemma sequential_finish p Φ Ψ :
    sequential_wp m δ p Φ -∗
    (∀ v, Φ v ==∗ Ψ v) -∗ sequential_wp m δ p Ψ.
  Proof.
    iIntros "Hwp Hfinish". iApply (wp_fupd (Λ := lang) NotStuck ⊤ p Ψ).
    iApply (sequential_wand with "Hwp"). iIntros (v) "Hr". by iMod ("Hfinish" with "Hr").
  Qed.
End Cleanup.

(* Only object and exception exits cross this calling convention.
   A returning internal scalar must first be boxed by an expression. *)
Definition frame_result {W Id} (action : effect W Id Id) w
    (r : expression_result Id) after :=
  ∃ out, r = tagged_exit ObjectValue out ∧ action w out after.

Lemma frame_scalar_rejected {W Id} (action : effect W Id Id) w n after :
  ¬ frame_result action w (Returned (ScalarValue n)) after.
Proof. by intros ([x|e] & Htag & _). Qed.

Section Frame.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable body : expression_body Name Id.
  Local Notation machine xs := (expression_sequence api (body_pool body) (body_inputs xs)).
  Local Notation result := (api_result Id Id).
  Local Notation state := (machine_state W Id).

  Section Entry.
    Context `{!invGS Σ, !ghost_varG Σ state}.
    Variable δ : gname.

    Definition frame_reply (Φ : result -> iProp Σ) (r : expression_result Id) :=
      (∃ out, ⌜r = tagged_exit ObjectValue out⌝ ∗ Φ out)%I.

    Definition frame_entry : binding Σ (Id * list Id) result.
    Proof.
      refine {| run := λ arg Φ, match lower_frame body arg.2 with
        | None => False%I
        | Some code => sequential_wp (machine arg.2) δ (Evaluating [] code) (frame_reply Φ)
        end |}.
      iIntros (arg Φ Ψ) "H Hk". destruct (lower_frame body arg.2) as [code|]; last done.
      iApply (sequential_wand with "H"). iIntros (r) "H".
      iDestruct "H" as (out Htag) "Hr". iExists out. iSplit; first done.
      by iApply "Hk".
    Defined.

    Lemma run_frame_entry f xs code Φ :
      lower_frame body xs = Some code ->
      run frame_entry (f,xs) Φ =
        sequential_wp (machine xs) δ (Evaluating [] code) (frame_reply Φ).
    Proof. intros Hlower. by rewrite /frame_entry /= Hlower. Qed.
  End Entry.

  Context (Σ : gFunctors) `{!invGpreS Σ, !ghost_varG Σ state}.

  Theorem frame_entry_adequacy f xs code w (post : result -> W -> Prop) :
    lower_frame body xs = Some code ->
    (∀ `{!invGS Σ} δ, machine_token δ (w,None) -∗
      run (frame_entry δ) (f,xs) (λ out, ∃ after,
        machine_token δ (after,pending out) ∗ ⌜post out after⌝)%I) ->
    adequate (Λ := expression_machine api (body_pool body) (body_inputs xs))
      NotStuck (Evaluating [] code) (w,None)
      (λ r τ, ∃ out, r = tagged_exit ObjectValue out ∧ τ.2 = pending out ∧ post out τ.1).
  Proof.
    intros Hlower Hentry. apply (token_adequacy _ Σ).
    iIntros (Hinv δ) "Ht". iPoseProof (Hentry Hinv δ with "Ht") as "H".
    iEval (rewrite (run_frame_entry _ _ _ _ _ Hlower)) in "H".
    iApply (sequential_wand with "H"). iIntros (r) "H".
    iDestruct "H" as (out Htag after) "[Ht %Hpost]".
    iExists (after,pending out). iFrame. iPureIntro. by exists out.
  Qed.
End Frame.
