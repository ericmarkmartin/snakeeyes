From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing.
From SnakeEyes.Palladium Require Import ExpressionOwnership FrameControl.

(* At a request the caller keeps these roots separately from the
   callable and argument loans lent to the callee. An additional root
   protects the caller's code object throughout the activation. *)
Definition suspended_roots {Id} (k : frame_save Id) :=
  active_roots (saved_pool k) (saved_inputs k) (saved_stack k).

Section Suspension.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.

  Lemma sweep_suspended h rs (k : frame_save Id) :
    tracing_state γ h rs -∗ list_roots γ (suspended_roots k) ==∗
    tracing_state γ (sweep h rs) rs ∗ retired_facts γ (candidates h rs) ∗
    list_roots γ (suspended_roots k) ∗
    ⌜Forall (live (sweep h rs)) (suspended_roots k)⌝.
  Proof.
    iIntros "Hs Hrefs". iMod (trace_sweep with "Hs") as "([Hs Hfacts] & Hdead & _)".
    iDestruct (list_roots_live with "Hs Hrefs") as %Hlive. iModIntro. by iFrame.
  Qed.
End Suspension.
