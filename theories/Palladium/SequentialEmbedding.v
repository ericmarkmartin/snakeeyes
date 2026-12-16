From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre lifting.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Palladium Require Import Lockstep SequentialWP.

(* An outer interpreter can run a complete subprogram, then inspect
   its value and continue. The interpreters share their state, including
   the exception indicator. The outer interpreter cannot take a different
   step until the subprogram has produced a value. *)
Section Context.
  Context {T U A B S : Type}.
  Variable inner : sequential T A S.
  Variable outer : sequential U B S.
  Variable embed : T -> U.

  Record sequential_context : Prop := SequentialContext {
    context_active : ∀ p, result_of inner p = None -> result_of outer (embed p) = None;
    context_step : ∀ p σ q τ, advance inner p σ q τ -> advance outer (embed p) σ (embed q) τ;
    context_only : ∀ p σ d τ, result_of inner p = None -> advance outer (embed p) σ d τ ->
      ∃ q, d = embed q ∧ advance inner p σ q τ
  }.

  Context `{!invGS Σ, !ghost_varG Σ S}.
  Variable δ : gname.
  Local Notation target := (sequential_language outer).

  Theorem sequential_bind p Φ :
    sequential_context ->
    sequential_wp inner δ p (λ v, sequential_wp outer δ (embed (result_term inner v)) Φ) -∗
    sequential_wp outer δ (embed p) Φ.
  Proof.
    intros [Hactive Hforward Hback]. iIntros "Hwp". iLöb as "IH" forall (p).
    iEval (rewrite /sequential_wp wp_unfold /wp_pre /=) in "Hwp".
    destruct (result_of inner p) as [v|] eqn:Hval.
    { apply (of_to_val (Λ:=sequential_language inner) p v) in Hval as <-.
      iApply (fupd_wp (Λ:=target) NotStuck ⊤ _ Φ). done. }
    rewrite /sequential_wp wp_unfold /wp_pre /= (Hactive _ Hval).
    iIntros (σ ns κ κs nt) "HI".
    iMod ("Hwp" $! σ ns κ κs nt with "HI") as "[%Hsafe Hstep]".
    iModIntro. iSplit.
    { iPureIntro. destruct Hsafe as (obs & q & τ & forks & -> & -> & Hmove).
      exists [], (embed q), τ, []. split; first done. split; first done. by apply Hforward. }
    iIntros (d τ forks [-> [-> Hmove]]) "Hcred".
    destruct (Hback _ _ _ _ Hval Hmove) as (q & -> & Hq).
    iMod ("Hstep" $! q τ [] with "[] Hcred") as "H"; first done.
    iIntros "!>!>". iMod "H". iModIntro. iMod "H" as "(HI & Hwp & _)".
    iModIntro. iFrame "HI". iSplitL; last done. by iApply ("IH" with "Hwp").
  Qed.
End Context.
