From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CacheProgram EdgeTransfer.
From SnakeEyes.Iris Require Import Ownership Collection CountedGraph CountedTransition
  RegisteredRoots RegisteredHeap EdgeTransfer EdgeInstall.
Require SnakeEyes.Iris.RegisteredAlias.

(* Move an interior edge of a multi-field record to or from the
   ordinary root ledger, keeping the other field permissions and
   the pending indicator intact. Prefix and suffix identify one
   occurrence even when several fields point at the same object. *)
Section Edge.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable h : object_heap Id.
  Variable src : Id.
  Variable d : object_record Id.
  Variable pre post : list Id.
  Variable x : Id.
  Local Notation prior := (detached h src d pre post).
  Local Notation short := (omit_edge d pre post).
  Local Notation facts h := (group_facts γ (records h)).
  Local Notation rest := (group_facts γ (delete src (records h))).
  Local Notation extra rs := (register rs (Some x)).
  Hypothesis Hsrc : object_at h src d.
  Hypothesis Hslot : extra_edges d = pre ++ x :: post.

  Lemma long_facts : facts h ⊣⊢ object_fact γ src 1 d ∗ rest.
  Proof.
    have Ho : records h !! src = Some d by rewrite /records lookup_omap_id_Some.
    by rewrite /group_facts (big_sepM_delete _ _ _ _ Ho).
  Qed.

  Lemma short_facts : facts prior ⊣⊢ object_fact γ src 1 short ∗ rest.
  Proof.
    by rewrite /detached /group_facts /records omap_insert /= big_sepM_insert_delete.
  Qed.

  Theorem attach (w : W) rs err :
    whole γ η prior w (extra rs) err -∗ root γ x ==∗ whole γ η h w rs err.
  Proof.
    rewrite /whole /counted register_indicator short_facts long_facts.
    iIntros "([Hd $] & Hs & $ & $) Hx".
    iMod (give_edge γ h _ src d pre post x Hsrc Hslot with "Hs Hd Hx") as "[$ $]". done.
  Qed.

  Theorem detach (w : W) rs err :
    whole γ η h w rs err ==∗ whole γ η prior w (extra rs) err ∗ root γ x.
  Proof.
    rewrite /whole /counted register_indicator long_facts short_facts.
    iIntros "([Hd $] & Hs & $ & $)".
    iMod (take_edge γ h _ src d pre post x Hslot with "Hs Hd") as "($ & $ & $)". done.
  Qed.

  Corollary publish (w : W) rs err :
    root γ x -∗ whole γ η prior w rs err ==∗ root γ x ∗ whole γ η h w rs err.
  Proof.
    iIntros "Hx [Hfacts Hw]".
    iMod (RegisteredAlias.copy γ prior η w rs err (Some x)
      with "Hx Hw") as "($ & Hnew & Hw)".
    iApply (attach with "[Hfacts Hw] Hnew"). by iFrame.
  Qed.
End Edge.
