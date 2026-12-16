From iris.program_logic Require Import language.
From SnakeEyes.Palladium Require Import Lockstep FrameExecution.

(* Determinism at a single reachable point is enough. No assumption
   about unrelated runtime operations or arbitrary configurations is
   needed. The second type pair can also describe participant commands. *)
Definition unique_step {T U A B} (R : T -> U -> A -> B -> Prop) p σ q τ :=
  ∀ next after, R p σ next after <-> next = q ∧ after = τ.

Section Forced.
  Context {T V State : Type}.
  Variable m : sequential T V State.
  Local Notation lang := (sequential_language m).
  Local Notation steps := (nsteps (Λ := lang)).
  Local Notation final := (result_term m).
  Local Notation move := (advance m).

  Inductive forced : nat -> T -> State -> T -> State -> Prop :=
    | ForcedDone p σ : forced 0 p σ p σ
    | ForcedMore n p σ u υ q τ :
        unique_step move p σ u υ -> forced n u υ q τ -> forced (S n) p σ q τ.

  Lemma forced_append n p σ q τ k u υ :
    forced n p σ q τ -> forced k q τ u υ -> forced (n + k) p σ u υ.
  Proof. induction 1; first done. intros. by econstructor; [done|apply IHforced]. Qed.

  Lemma forced_run n p σ q τ :
    forced n p σ q τ -> steps n ([p],σ) [] ([q],τ).
  Proof.
    induction 1 as [|n p σ u υ q τ Hstep _ IH]; first constructor.
    apply (sequential_more m). exists u, υ. split; last done. by apply Hstep.
  Qed.

  Lemma forced_not_final v σ q τ : ¬ move (final v) σ q τ.
  Proof.
    intros Hmove. have Hprim : prim_step (l := lang) (final v) σ [] q τ [] by done.
    by apply val_stuck in Hprim; rewrite to_of_val in Hprim.
  Qed.

  (* A terminating run must contain the entire forced prefix. *)
  Lemma forced_suffix n p σ q τ k v after :
    forced n p σ q τ -> steps k ([p],σ) [] ([final v],after) ->
    ∃ left, k = n + left ∧ steps left ([q],τ) [] ([final v],after).
  Proof.
    intros Hforced. induction Hforced as [p σ|n p σ u υ q τ Hstep _ IH] in k |- *.
    - intros Hrun. by exists k.
    - destruct k as [|k].
      + inversion 1; subst. exfalso. eapply forced_not_final. by apply Hstep.
      + intros Hrun. apply (sequential_more m) in Hrun as (r & α & Hnext & Hrest).
        apply Hstep in Hnext as [-> ->].
        destruct (IH k Hrest) as (left & -> & Htail). by exists left.
  Qed.

  Theorem forced_exact n p σ v τ k x after :
    forced n p σ (final v) τ ->
    (steps k ([p],σ) [] ([final x],after) <-> k = n ∧ x = v ∧ after = τ).
  Proof.
    intros Hprefix. split; last by intros (-> & -> & ->); apply forced_run.
    intros Hrun. destruct (forced_suffix _ _ _ _ _ _ _ _ Hprefix Hrun) as ([|left] & -> & Htail).
    - inversion Htail; subst. rewrite Nat.add_0_r. split; first done. split; last done.
      apply (inj (of_val (l := lang))). change (final x = final v). congruence.
    - apply (sequential_more m) in Htail as (q & υ & Hmove & _).
      by apply forced_not_final in Hmove.
  Qed.
End Forced.
