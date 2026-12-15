From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Contract Reference Ownership GraphRead GraphHandles GraphIndicator.

(* The public API contracts existentially hide other roots. A runtime
   implementing the same bindings can also retain the exact multiset
   across each step, e.g. to justify a subsequent collection. *)
Section Roots.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.

  Lemma run_pin h rs x (Φ : option Id -> iProp Σ) :
    live h x -> object_store γ h rs -∗
    (object_store γ h (rs ⊎ {[+ x +]}) -∗ root γ x -∗ Φ (Some x)) -∗
    run (graph_pin γ) (Some x) Φ.
  Proof. iIntros (Hx) "Hs Hk". iExists h, rs. by iFrame. Qed.

  Lemma run_drop h rs x (Φ : unit -> iProp Σ) :
    object_store γ h rs -∗ root γ x -∗
    (object_store γ h (rs ∖ {[+ x +]}) -∗ Φ tt) -∗ run (graph_drop γ) (Some x) Φ.
  Proof. iIntros "Hs Hx Hk". iExists h, rs. by iFrame. Qed.

  Context `{!ghost_varG Σ (option Id)}.
  Variable η : gname.
  Definition error_slot (err : option Id) :=
    (ghost_var η 1 err ∗ indicator_root γ id err)%I.

  Lemma run_swap old next (Φ : option Id -> iProp Σ) :
    error_slot old -∗ indicator_root γ id next -∗
    (error_slot next -∗ indicator_root γ id old -∗ Φ old) -∗
    run (graph_swap γ η) next Φ.
  Proof.
    iIntros "[Hv Hx] Hy Hk". iExists old. iFrame. iIntros "Hv Hy Hx".
    iApply ("Hk" with "[Hv Hy] Hx"). by iFrame.
  Qed.

  Lemma run_install h rs x (Φ : unit -> iProp Σ) :
    live h x -> object_store γ h rs -∗ error_slot None -∗
    (object_store γ h (rs ⊎ {[+ x +]}) -∗ error_slot (Some x) -∗ Φ tt) -∗
    run (graph_raise γ η) (Some x) Φ.
  Proof.
    iIntros (Hx) "Hs He Hk". iApply (run_pin _ _ _ _ Hx with "Hs").
    iIntros "Hs Hx". iApply (run_swap None (Some x) _ with "He Hx").
    iIntros "He _". by iApply ("Hk" with "Hs He").
  Qed.

  Lemma run_clear_installed h rs x (Φ : unit -> iProp Σ) :
    object_store γ h rs -∗ error_slot (Some x) -∗
    (object_store γ h (rs ∖ {[+ x +]}) -∗ error_slot None -∗ Φ tt) -∗
    run (graph_clear γ η) tt Φ.
  Proof.
    iIntros "Hs He Hk". iApply (run_swap _ None _ with "He []"); first done.
    iIntros "He Hx". iApply (run_drop with "Hs Hx").
    iIntros "Hs". by iApply ("Hk" with "Hs He").
  Qed.

  Lemma run_probe_installed h rs x d (Φ : option Id -> iProp Σ) :
    object_at h x d -> object_store γ h rs -∗ error_slot (Some x) -∗
    (object_store γ h rs -∗ error_slot (Some x) -∗ Φ (Some (class_id d))) -∗
    run (graph_occurred γ η) tt Φ.
  Proof.
    iIntros (Hd) "Hs [Hv Hx] Hk". iExists (Some x). iFrame "Hv". iIntros "Hv".
    iApply (run_graph_read γ probe_class h rs (Some x) (Some (class_id d)) _ with "Hs").
    { by rewrite /probe_class Hd. }
    iIntros "Hs". iApply ("Hk" with "Hs [Hv Hx]"). by iFrame.
  Qed.
End Roots.
