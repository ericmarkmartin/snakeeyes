From Stdlib Require Import List.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing ContextEdge CacheProgram RootDrain LastRoot
  ContextActions ContextCases QuietPrefix.
From SnakeEyes.Iris Require Import Ownership Collection RootList ExtendedCoverage RegisteredHeap.
Require SnakeEyes.Iris.RegisteredAlias SnakeEyes.Iris.TupleRelease SnakeEyes.Iris.QuietPrefix.
From SnakeEyes.Runtime Require Import ArgsFinalizer.

Section Teardown.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Local Notation setup γ η twice := (whole γ η (installed twice) published (register rs (Some old)) None).
  Local Notation queue γ η twice :=
    (whole γ η active published (pinned rs (rev (items twice))) None).
  Local Notation ready γ η := (whole γ η active published payload_root None).

  Definition holding γ η twice := (setup γ η twice ∗ root γ old)%I.
  Definition decision twice (keep : bool) :=
    last_root (installed twice) (if keep then register rs (Some old) else rs) old = negb keep.

  (* A getter before assignment issues a second occurrence. If present,
     the getter keeps the old tuple alive across the setter's decrement.
     The returned root is then the getter's own copy. *)
  Lemma exchange twice keep γ η :
    root γ target -∗ whole γ η (before twice) original rs None ==∗
      ⌜decision twice keep⌝ ∗ root γ target ∗ holding γ η twice.
  Proof.
    iIntros "Ht Hw". have Hlast : decision twice keep := retained twice keep.
    iFrame (Hlast). destruct keep.
    - iMod (RegisteredHeap.read γ η (live_site twice) current original rs None
        with "Hw") as "[Hw Hget]".
      iMod (RegisteredHeap.publish γ η (live_site twice) current original published
        (register rs (Some old)) None (Some target) eq_refl with "Ht Hw")
        as "($ & [Hfacts Hw] & Hold)".
      iMod (RegisteredAlias.release γ (installed twice) η published (register rs (Some old))
        None (Some old) with "Hw Hold") as "Hw". by iFrame.
    - by iApply (RegisteredHeap.publish γ η (live_site twice) current original published
        rs None (Some target) eq_refl with "Ht Hw").
  Qed.

  Lemma install twice keep :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ ⌜decision twice keep⌝ ∗ holding γ η twice.
  Proof.
    iMod (initialized (before twice) callers original (closed twice) (inputs twice))
      as (γ η) "(Hfacts & Hcaller & Hw)".
    iEval (rewrite /callers list_roots_cons list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "(Hsrc & Htarget & Hrest)".
    iMod (exchange twice keep γ η with "Htarget [Hfacts Hw]") as "(Hlast & Ht & H)".
    { by iSplitL "Hfacts". }
    iModIntro. iExists γ,η. iFrame "Hlast H". by rewrite /callers list_roots_cons list_roots_cons; iFrame.
  Qed.

  (* A second getter may already have issued an additional root.
     The check includes that occurrence throughout the teardown. *)
  Lemma unpack_in twice ledger γ η :
    last_root (installed twice) ledger old = true ->
    whole γ η (installed twice) published (register ledger (Some old)) None -∗
      root γ old ==∗ whole γ η active published (pinned ledger (rev (items twice))) None ∗
      retired γ old ∗ list_roots γ (rev (items twice)).
  Proof.
    iIntros (Hlast) "Hw Ht".
    iMod (TupleRelease.transfer_counted γ η (installed twice) published ledger None old
      _ _ (shape twice) Hlast with "Hw Ht") as "(Hw & $ & $)".
    by iEval (rewrite empty_slot) in "Hw".
  Qed.

  Lemma unpack twice γ η :
    setup γ η twice -∗ root γ old ==∗
    queue γ η twice ∗ retired γ old ∗ list_roots γ (rev (items twice)).
  Proof. apply unpack_in, last. Qed.

  (* Only the final occurrence can run the callback. In the two-slot
     case the first decrement gives up its own root and leaves another. *)
  Definition guard twice :=
    (twice = true -> last_root active payload_root payload = false) ∧
    last_root active rs payload = true.

  Lemma first_payload twice ledger :
    last_root active ledger payload = true ->
    first active ledger (rev (items twice)) =
      Some ((if twice then [payload] else []),payload,[]).
  Proof.
    intros Hlast. destruct twice; cbn [items rev app first];
      rewrite !pin_empty ?pin_cons ?pin_empty ?extra_root Hlast; done.
  Qed.

  Lemma schedule_in twice ledger γ η :
    last_root active ledger payload = true ->
    whole γ η active published (pinned ledger (rev (items twice))) None -∗
      list_roots γ (rev (items twice)) ==∗
    whole γ η active published (register ledger (Some payload)) None ∗ root γ payload.
  Proof.
    iIntros (Hlast) "Hw Hitems".
    iMod (QuietPrefix.handoff γ η active published ledger None (rev (items twice))
      _ _ _ (first_payload twice ledger Hlast) with "Hw Hitems") as "(Hw & $ & _)".
    by iEval (rewrite pin_empty) in "Hw".
  Qed.

  Lemma schedule twice γ η :
    queue γ η twice -∗ list_roots γ (rev (items twice)) ==∗
    ready γ η ∗ root γ payload ∗
    ⌜guard twice⌝.
  Proof.
    iIntros "Hw Hitems". have Hlast : guard twice by rewrite /guard; destruct once; auto.
    iFrame (Hlast). by iApply (schedule_in twice rs γ η (proj2 once) with "Hw Hitems").
  Qed.

  Theorem prepared twice γ η :
    holding γ η twice ==∗ retired γ old ∗ ready γ η ∗ root γ payload ∗ ⌜guard twice⌝.
  Proof.
    iIntros "[Hw Hold]".
    iMod (unpack twice with "Hw Hold") as "(Hw & Hdead & Hitems)".
    iMod (schedule twice with "Hw Hitems") as "(Hw & Hx & %Hguard)".
    iModIntro. by iFrame.
  Qed.
End Teardown.
