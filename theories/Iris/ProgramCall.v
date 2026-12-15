From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Objects.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership OperatorPhase
  GraphTransition PoolCall Realization LengthConversion.

(* Deterministic pool operations with a recoverable program semantics.
   A read preserves a pending exception. A release records that same
   exception in the world and consumes one owned temporary. *)
Section Program.
  Context `{Countable Id, !objectsG Σ Id} {W : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation runtime := (state (W:=W) γ pool η).
  Local Notation hold := (root γ).
  Local Notation owned := (accepted_ref hold).

  Definition read {A B} (fn : A -> W -> B) :=
    transition γ pool η (λ a w err, (fn a w,w,err)) (λ _, None) (λ _, None).
  Definition release (update : Id -> option Id -> W -> W) :=
    transition γ pool η (λ x w err, (tt,update x err w,err)) Some (λ _, None).

  Lemma realize_read {A B} (fn : A -> W -> B) : realizable (read fn).
  Proof. apply realize_transition. Qed.
  Lemma realize_release update : realizable (release update).
  Proof. apply realize_transition. Qed.

  Hypothesis Hlive : ∀ x, live pool x.

  Lemma intact err : available pool err.
  Proof. destruct err; [apply Hlive|done]. Qed.

  Lemma run_read {A B} (fn : A -> W -> B) a w err Φ :
    runtime w err -∗ (runtime w err -∗ Φ (fn a w)) -∗ run (read fn) a Φ.
  Proof.
    iIntros "Hw Hk". iExists w,err. iFrame. iSplit; first by iPureIntro; apply intact.
    iSplit; first done. iIntros "Hw _". by iApply "Hk".
  Qed.

  Lemma release_ok update :
    ⊢ drop_value_spec runtime hold (released update) (release update).
  Proof.
    iIntros "!>" (x err w) "Hx Hw". iExists w,err. iFrame.
    iSplit; first by iPureIntro; apply intact.
    iIntros "Hw _". iExists (update x err w). by iFrame.
  Qed.

  Lemma run_program {A B} (fn : A -> program W B Id) give a w :
    runtime w None -∗ run_effect runtime (invoke γ pool η fn give) a (related (fn a)) w
      (λ out _, success_refs (λ b, owned (give b)) out).
  Proof.
    iIntros "Hw". iApply (invoke_total γ pool η fn give a w _ Hlive with "Hw").
    iIntros "Hw Hr". iExists (fn a w).2. iFrame "Hw". iSplit; first done.
    by destruct (fn a w) as [[value|e] last].
  Qed.

  Lemma run_report {A B} (raise : A -> W -> Id * W) a w :
    runtime w None -∗ run_effect runtime
      (invoke γ pool η (λ why, fail (A:=B) (raise why)) (λ _, None))
      a (reject (reported (raise a))) w (λ _ _, emp).
  Proof.
    iIntros "Hw". iApply (invoke_total γ pool η _ _ a w _ Hlive with "Hw").
    iIntros "Hw _". iExists (raise a w).2. iFrame.
    iPureIntro. by exists (raise a w).1.
  Qed.
End Program.
