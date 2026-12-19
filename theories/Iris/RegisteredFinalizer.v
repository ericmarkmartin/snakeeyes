From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing Finalizers CacheProgram.
Require SnakeEyes.Runtime.GC.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedGraph CountedTransition RegisteredRoots
  RegisteredHeap Finalizers.

(* The pending exception is a separate owned occurrence. It must be
   counted by the trace, including when it aliases a callback temporary.
   Registration and collection frame the client's world and indicator. *)
Section Bridge.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id bool,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Implicit Types (κ : gname) (w : finalizer_world Id) (s : W)
    (x : Id) (rs : gmultiset Id) (err : option Id).

  Lemma arm_first h s rs err x :
    live h x -> whole γ η h s rs err ==∗
    ∃ κ, table κ {[x := false]} ∗ whole γ η h s rs err.
  Proof.
    iIntros (Hlive) "(Hfacts & Hs & Hv & He)".
    iMod (allocate_registry γ h (with_indicator rs err) with "[Hs Hfacts]")
      as (κ) "Hs"; first by iFrame.
    iMod (arm_finalizer γ κ (FinalizerWorld h (with_indicator rs err) ∅)
      x (lookup_empty x) Hlive with "Hs") as "([Hs Hfacts] & Htable & _)".
    iModIntro. iExists κ. by iFrame.
  Qed.

  Lemma begin_method κ w s rs err x :
    roots w = with_indicator rs err ->
    (∀ y, armed w y -> live (graph w) y) -> armed w x ->
    table κ (finalizers w) -∗ whole γ η (graph w) s rs err ==∗
    table κ (finalizers (start w x)) ∗ finalized κ x ∗ root γ x ∗
    whole γ η (graph w) s (register rs (Some x)) err.
  Proof.
    iIntros (Hroots Hlive Hx) "Htable (Hfacts & Hs & Hv & He)".
    iMod (begin_callback γ κ w x Hx with "[Hs Hfacts Htable]")
      as "(([Hs Hfacts] & $ & _) & $ & $)".
    { iSplitL "Hs Hfacts"; last by iFrame.
      rewrite /tracing_state Hroots. by iFrame. }
    iEval (rewrite /start /= Hroots) in "Hs".
    rewrite /whole /counted register_indicator. by iFrame.
  Qed.

  Context {E : Type}.
  Variable ops : finalizer_ops Id E.

  Theorem complete κ before w xs s rs err :
    roots w = with_indicator rs err ->
    (∀ y, armed w y -> live (graph w) y) ->
    pass ops xs before w -> ready w ->
    table κ (finalizers w) -∗ whole γ η (graph w) s rs err ==∗
    table κ (finalizers w) ∗ whole γ η (graph (retire w)) s rs err ∗
    retired_facts γ (reclaimed w) ∗
    ⌜NoDup xs ∧ GC.collect (traced_cycle ops) (GC.GCState true false before)
      (Z.of_nat (size (reclaimed w))) (GC.GCState true false (retire w))⌝.
  Proof.
    iIntros (Hroots Hlive Hpass Hready) "Htable (Hfacts & Hs & Hv & He)".
    iMod (complete_pass ops γ κ before w xs Hpass Hready with "[Hs Hfacts Htable]")
      as "(([Hs Hfacts] & Htable & _) & $ & $)".
    { iSplitL "Hs Hfacts"; last by iFrame.
      rewrite /tracing_state Hroots. by iFrame. }
    iEval (rewrite /retire /= Hroots) in "Hs".
    iEval (rewrite /retire /= Hroots) in "Hfacts".
    rewrite /retire /= Hroots. by iFrame.
  Qed.
End Bridge.
