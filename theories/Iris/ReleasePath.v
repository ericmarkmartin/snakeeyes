From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing EdgeTransfer ReleasePath CacheProgram.
From SnakeEyes.Iris Require Import Ownership Collection EdgeTransfer CountedGraph
  CountedTransition RegisteredRoots.

Section Release.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Local Notation facts h := (group_facts γ (records h)).
  Local Notation held rs x := (rs ⊎ {[+ x +]}).

  (* Keep the child alive as an independent occurrence before giving
     up the parent's occurrence. Frame the rest of the object table. *)
  Lemma move h rs x d i y :
    object_at h x d -> extra_edges d !! i = Some y ->
    facts h -∗ object_store γ h (held rs x) -∗ root γ x ==∗
      facts (peel h x d i) ∗ object_store γ (peel h x d i) (held rs y) ∗ root γ y.
  Proof.
    iIntros (Hd Hy) "Hfacts Hs Hx".
    have Ho : records h !! x = Some d.
    { by rewrite /records lookup_omap_id_Some. }
    iEval (rewrite /group_facts (big_sepM_delete _ _ _ _ Ho)) in "Hfacts".
    iDestruct "Hfacts" as "[Hd Hrest]".
    iMod (take_edge γ h (held rs x) x d _ _ y (occurrence _ _ _ Hy)
      with "Hs Hd") as "(Hs & Hd & $)".
    iMod (root_release with "Hs Hx") as "Hs".
    have Hroots : (held (held rs x) y) ∖ {[+ x +]} = held rs y by multiset_solver.
    iEval (rewrite Hroots) in "Hs".
    iModIntro. iSplitR "Hs"; last done.
    rewrite /peel /detached /group_facts /records omap_insert /= big_sepM_insert_delete.
    by iFrame.
  Qed.

  Theorem transfer h rs x path y k :
    releases rs h x path y k ->
    facts h -∗ object_store γ h (held rs x) -∗ root γ x ==∗
      facts k ∗ object_store γ k (held rs y) ∗ root γ y.
  Proof.
    intros Hpath. induction Hpath as [|h x d i tail z y k Hlast Hd Hz Htail IH].
    - by iIntros "$ $ $".
    - iIntros "Hfacts Hs Hx".
      iMod (move h rs x d i z Hd Hz with "Hfacts Hs Hx") as "(Hfacts & Hs & Hz)".
      by iApply (IH with "Hfacts Hs Hz").
  Qed.

  Context {W : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable η : gname.
  Local Notation state h w rs err x := (counted γ h η w (register rs (Some x)) err).

  (* A path may be interrupted at a child with another root. This
     single edge move leaves both child occurrences available. *)
  Lemma move_counted h (w : W) rs err x d i y :
    object_at h x d -> extra_edges d !! i = Some y ->
    facts h -∗ state h w rs err x -∗ root γ x ==∗
      facts (peel h x d i) ∗ state (peel h x d i) w rs err y ∗ root γ y.
  Proof.
    intros Hd Hy. rewrite /counted !register_indicator.
    iIntros "Hfacts (Hs & Hv & He) Hx".
    iMod (move h _ x d i y Hd Hy with "Hfacts Hs Hx") as "($ & Hs & $)".
    by iFrame.
  Qed.

  Theorem transfer_counted h (w : W) rs err x path y k :
    follow h (with_indicator rs err) x path = Some (y,k) ->
    facts h -∗ state h w rs err x -∗ root γ x ==∗
      facts k ∗ state k w rs err y ∗ root γ y.
  Proof.
    intros Hpath. apply follow_exact in Hpath.
    rewrite /counted !register_indicator.
    iIntros "Hfacts (Hs & Hv & He) Hx".
    iMod (transfer _ _ _ _ _ _ Hpath with "Hfacts Hs Hx") as "($ & Hs & $)".
    by iFrame.
  Qed.
End Release.
