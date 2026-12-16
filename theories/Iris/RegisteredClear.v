From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram.
From SnakeEyes.Iris Require Import Contract Ownership Indicator LoanFrame
  CountedTransition RegisteredReply Realization.

Section Clear.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable dismiss : Id -> S -> S.
  Local Notation current := (registered γ pool η).
  Local Notation W := (world S Id).

  (* Clearing drops only the indicator's occurrence. The destructor
     may change the world even if an outer operation ignores the error. *)
  Definition step (_ : unit) s (err : option Id) :=
    (tt,match err with Some e => dismiss e s | None => s end,@None Id).
  Definition entry := counted_step γ pool η step (λ _,None) (λ _,None).
  Definition release e (w t : W) := t = (dismiss e w.1,w.2).

  Theorem implement : ⊢ clear_spec current release entry.
  Proof.
    iIntros "!>" ([s rs] err) "Hw".
    iApply (run_counted γ pool η step (λ _,None) (λ _,None) tt s rs err _
      with "Hw []"); [done|done|done|].
    iIntros "Hw _". iExists ((step tt s err).1.2,rs). iFrame.
    by destruct err.
  Qed.

  Lemma realize : realizable entry.
  Proof. apply realize_counted. Qed.
End Clear.

Lemma reserve_clear {Σ : gFunctors} {W E : Type}
    (extra : iProp Σ) (runtime : W -> option E -> iProp Σ) release clear :
  clear_spec runtime release clear -∗ clear_spec (reserved extra runtime) release clear.
Proof.
  iIntros "#Hclear !>" (s err) "[Hextra Hw]".
  iApply (run_wand clear with "(Hclear Hw)"). iIntros (_) "H".
  iDestruct "H" as (t Hd) "Hw". iExists t. by iFrame.
Qed.
