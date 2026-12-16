From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop.
From SnakeEyes.Iris Require Import Contract Effects Ownership Size Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP Expression
  ExpressionMachine ExpressionEffects ExpressionOwnership ExpressionBoundary
  ExpressionTyping ExpressionWP ExpressionFrame ExpressionEntry ExpressionFrameRoots.

Section Body.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable body : expression_body Name Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation table := (body_pool body).
  Local Notation policy := (private_roots extra).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation hold := (root γ).
  Local Notation refs := (positional_refs hold).
  Local Notation inputs := body_inputs.
  Local Notation machine xs := (expression_sequence api table (inputs xs)).

  Definition frame_ready xs w action :=
    ∃ code, lower_frame body xs = Some code ∧ Forall (live (heap w)) (body_roots body) ∧
      expression_typed api table (inputs xs) γ heap policy (frame_result action w) [] code w.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.

  (* This open rule also accepts proofs that use capabilities from
     outside the expression's own typing derivation. *)
  Definition frame_proof δ xs w action :=
    (∃ code, ⌜lower_frame body xs = Some code ∧ Forall (live (heap w)) (body_roots body)⌝ ∗
      (machine_token δ (w,None) -∗
       protected_frame γ heap policy (input_roots table (inputs xs)) w None -∗
       sequential_wp (machine xs) δ (Evaluating [] code)
         (expression_post table (inputs xs) γ δ heap policy (frame_result action w))))%I.

  Lemma frame_proof_typed δ xs w action :
    frame_ready xs w action -> ⊢ frame_proof δ xs w action.
  Proof.
    intros (code & Hlower & Hlive & Htyped).
    iExists code. iSplit; first done. by iApply (expression_typed_wp _ _ _ _ _ _ _ _ _ _ _ Htyped).
  Qed.

  Context {Frame Native : Type}.
  Variable m : call_semantics W Id Id Frame Native.
  Variable key : Frame.
  Variable δ : gname.
  Local Notation selected := (PythonFrame (Native := Native) key).
  Local Notation runtime := (physical δ core).
  Local Notation implementation := (frame_entry api body δ).
  Local Notation action := (enter m selected).

  Theorem frame_body_wp :
    (□ ∀ f xs w, ⌜resolve m f xs w = selected⌝ -∗
      hold f -∗ refs xs -∗ core w None -∗
        hold f ∗ refs xs ∗ core w None ∗ frame_proof δ xs w (action f xs)) -∗
    body_spec m runtime hold selected implementation.
  Proof.
    iIntros "#Hentry !>" (f xs w Hselect) "Hf Hxs [Ht Hcore]".
    iDestruct ("Hentry" $! f xs w with "[//] Hf Hxs Hcore") as "(Hf & Hxs & Hcore & Hbody)".
    iDestruct "Hbody" as (code [Hlower Hlive]) "Hwp".
    rewrite /run_effect (run_frame_entry _ _ _ _ _ _ _ Hlower).
    iApply (sequential_update (machine xs) δ).
    iMod (frame_load body γ heap extra _ _ Hlive with "Hxs Hcore") as "[Hcode Hinit]".
    iPoseProof ("Hwp" with "Ht Hinit") as "Hrun". iModIntro.
    iApply (sequential_finish with "Hrun"). iIntros (r) "H".
    iDestruct "H" as (after) "(Ht & Hframe & %Hresult)".
    destruct Hresult as (out & -> & Haction).
    have Hpending : pending (tagged_exit ObjectValue out) = pending out by destruct out.
    iEval (rewrite Hpending) in "Ht".
    iEval (rewrite Hpending) in "Hframe".
    iMod (frame_unload body γ heap extra xs after out with "Hcode Hframe")
      as "(Hxs & Hres & Hcore)".
    iModIntro. iExists out. iSplit; first done. iExists after. by iFrame.
  Qed.

  Corollary frame_body_from_runtime :
    (□ ∀ f xs w, ⌜resolve m f xs w = selected⌝ -∗
      hold f -∗ refs xs -∗ core w None -∗
        hold f ∗ refs xs ∗ core w None ∗ ⌜frame_ready xs w (action f xs)⌝) -∗
    body_spec m runtime hold selected implementation.
  Proof.
    iIntros "#H". iApply frame_body_wp.
    iIntros "!>" (f xs w Hselect) "Hf Hxs Hcore".
    iDestruct ("H" $! f xs w with "[//] Hf Hxs Hcore") as "($ & $ & $ & %Hready)".
    by iApply frame_proof_typed.
  Qed.

  Theorem frame_body_spec :
    (∀ f xs w, resolve m f xs w = selected -> frame_ready xs w (action f xs)) ->
    ⊢ body_spec m runtime hold selected implementation.
  Proof.
    intros Hready. iApply frame_body_from_runtime.
    iIntros "!>" (f xs w Hselect) "Hf Hxs Hcore". iFrame.
    iPureIntro. by apply Hready.
  Qed.
End Body.
