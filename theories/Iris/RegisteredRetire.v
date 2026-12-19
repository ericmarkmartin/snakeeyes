From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects LastRoot.
From SnakeEyes.Iris Require Import Ownership Collection Tracing TracingUpdates
  CountedGraph CountedTransition RegisteredHeap.

(* After a callback has returned its temporary root, repeat the check
   in the actual post-call graph. A published edge, an independent
   occurrence or a pending indicator blocks immediate retirement. *)
Theorem retire {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}
    γ η h (w : W) rs err x d :
  object_at h x d -> last_root h (with_indicator rs err) x = true ->
  whole γ η h w rs err ==∗ whole γ η (<[x := None]> h) w rs err ∗ retired γ x.
Proof.
  iIntros (Hx Hlast) "(Hfacts & Hs & Hv & He)".
  have Hfree := proj1 (proj1 (last_root_exact _ _ _) Hlast).
  iMod (traced_retire _ _ _ _ _ Hx Hfree (last_isolated _ _ _ Hlast)
    with "[Hs Hfacts]") as "([Hs Hfacts] & $)"; first by iFrame.
  by iFrame.
Qed.
