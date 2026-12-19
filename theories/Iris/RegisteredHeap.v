From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing ContextEdge CacheProgram.
From SnakeEyes.Iris Require Import Ownership OperatorPhase Collection CountedTransition
  RegisteredContext RootRelease.
Require SnakeEyes.Iris.RegisteredAlias.

(* Counted authority and one permission per live record. A callback
   may exchange a field and retire records elsewhere in the same graph. *)
Section Whole.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation held := (accepted_ref (root γ)).
  Definition whole h (w : W) rs err :=
    (group_facts γ (records h) ∗ counted γ h η w rs err)%I.

  Lemma collect h w rs err :
    whole h w rs err ==∗ RootRelease.observed γ η h rs err w.
  Proof. iIntros "[Hfacts Hw]". by iApply (RootRelease.collect with "Hfacts Hw"). Qed.

  Variable site : context_site Id.
  Variable slot : W -> option Id.
  Local Notation current w := (heap site (slot w)).
  Local Notation state w := (whole (current w) w).
  Local Notation rest := (Iris.ContextEdge.remainder γ site).

  Lemma focus w rs err :
    state w rs err ⊣⊢ storage γ η site slot w rs err ∗ rest.
  Proof. rewrite /whole comm. apply RegisteredContext.focus. Qed.

  Lemma read w rs err :
    state w rs err ==∗ state w (register rs (slot w)) err ∗ held (slot w).
  Proof.
    rewrite !focus. iIntros "[Hw Hr]".
    iMod (RegisteredContext.read with "Hw") as "[Hw $]". by iFrame.
  Qed.

  Lemma exchange w t rs err v :
    slot t = v -> held v -∗ state w (register rs v) err ==∗
      state t (register rs (slot w)) err ∗ held (slot w).
  Proof.
    intros Ht. rewrite !focus. iIntros "Hx [Hw Hr]".
    iMod (RegisteredContext.exchange γ η site slot w t rs err v Ht with "Hw Hx") as "[Hw $]".
    by iFrame.
  Qed.

  (* A getter may have supplied the original occurrence. It remains
     independently usable while the displaced field is being disposed. *)
  Theorem publish w t rs err v :
    slot t = v -> held v -∗ state w rs err ==∗
      held v ∗ state t (register rs (slot w)) err ∗ held (slot w).
  Proof.
    iIntros (Ht) "Hx [Hfacts Hw]".
    iMod (RegisteredAlias.copy γ (current w) η w rs err v with "Hx Hw") as "($ & Hnew & Hw)".
    iApply (exchange _ _ _ _ v Ht with "Hnew [Hfacts Hw]"). by iFrame.
  Qed.
End Whole.
