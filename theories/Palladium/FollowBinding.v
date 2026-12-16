From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Palladium Require Import Lockstep SequentialWP SequentialEmbedding
  SequentialRuns SequentialFollow.

Section Follow.
  Context {T U A B C State : Type}.
  Variable first : sequential T A State.
  Variable second : sequential U B State.
  Variable choose : A -> C + U.
  Variable combine : A -> B -> C.
  Local Notation m := (follow_sequence first second choose combine).
  Local Notation start := (use_first first second choose combine).
  Local Notation rest := (use_second (T:=T) second combine).

  Lemma completes_second n saved q σ out τ :
    completes_in m n (rest saved q) σ out τ <->
      ∃ b, completes_in second n q σ b τ ∧ combine saved b = out.
  Proof.
    rewrite (completes_bind second m _ (second_context _ _ _ _ saved)). split.
    - intros (b & u & k & l & -> & Hrun & Hfinish). rewrite second_done in Hfinish.
      apply (completes_value m) in Hfinish as [-> [Hb ->]]. rewrite Nat.add_0_r. by exists b.
    - intros (b & Hrun & <-). exists b, τ, n, 0. split; first by rewrite Nat.add_0_r.
      split; first done. rewrite second_done. constructor.
  Qed.

  (* Selecting a continuation costs no machine steps. The intermediate
     state includes private resources and any pending exception. *)
  Theorem follow_cost n p σ out τ :
    completes_in m n (start p) σ out τ <->
      ∃ a mid k l, n = k + l ∧ completes_in first k p σ a mid ∧
        match choose a with
        | inl r => l = 0 ∧ r = out ∧ mid = τ
        | inr q => ∃ b, completes_in second l q mid b τ ∧ combine a b = out
        end.
  Proof.
    rewrite (completes_bind first m _ (first_context _ _ _ _)).
    setoid_rewrite first_done. unfold next_from.
    split; intros (a & mid & k & l & -> & Hrun & Hrest);
      exists a, mid, k, l; (split; first done); (split; first done).
    - destruct (choose a); [by apply (completes_value m)|by apply completes_second].
    - destruct (choose a); [by apply (completes_value m)|by apply completes_second].
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ State}.
  Variable δ : gname.

  Theorem wp_follow p Φ :
    sequential_wp first δ p (λ a,
      match choose a with
      | inl r => Φ r
      | inr q => sequential_wp second δ q (λ b, Φ (combine a b))
      end) -∗ sequential_wp m δ (start p) Φ.
  Proof.
    iIntros "H". iApply (sequential_bind first m _ δ _ Φ (first_context _ _ _ _)).
    iApply (sequential_wand with "H"). iIntros (v) "H". rewrite first_done /next_from.
    destruct (choose v) as [r|q]; first by iApply (sequential_done m δ).
    iApply (sequential_bind second m _ δ _ Φ (second_context _ _ _ _ v)).
    iApply (sequential_wand with "H"). iIntros (b) "H". rewrite second_done.
    by iApply (sequential_done m δ).
  Qed.
End Follow.
