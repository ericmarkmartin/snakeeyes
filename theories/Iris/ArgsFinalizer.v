From stdpp Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing ExceptionFields ContextEdge
  CacheProgram ContextActions ContextCases.
From SnakeEyes.Iris Require Import Contract Ownership Collection RootList RegisteredContext
  RegisteredHeap ContextRelease ArgsTeardown.
Require SnakeEyes.Iris.ExceptionSlot SnakeEyes.Iris.ArgsSlot SnakeEyes.Iris.BaselineSlot
  SnakeEyes.Iris.RootRelease SnakeEyes.Iris.RegisteredAlias.
From SnakeEyes.Runtime Require Import ArgsFinalizer.

Section Callback.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Local Notation state γ η := (storage γ η site slot).
  Local Notation saved := (register payload_root (Some target)).
  Local Notation borrowed := (register saved (Some spare)).
  Local Notation quiet γ η := (ContextRelease.action γ η site slot Some release).
  Local Notation whole_state γ η h w := (whole γ η h w rs None).

  (* The nested write displaces the replacement, whose caller and
     getter roots are both live. Its release is quiet in this run. *)
  Lemma quiet_release γ η :
    ⊢ ExceptionSlot.release_spec γ η site fields Args (quiet γ η).
  Proof.
    iIntros "!>" (w roots err x) "Hx Hw".
    iPoseProof (run_action γ η site slot Some release x w roots err eq_refl with "Hx Hw") as "H".
    iApply (run_wand (quiet γ η) with "H"). iIntros (_) "Hw".
    iExists (release x err w). iFrame. iPureIntro. by left.
  Qed.

  Lemma nested_set_at γ η ledger :
    root γ spare -∗ state γ η seen ledger None ==∗
    root γ spare ∗ state γ η assigned ledger None.
  Proof.
    iIntros "Hx Hw".
    iPoseProof (ArgsSlot.run_set γ η site fields write (quiet γ η)
      seen ledger None spare (commit_args seen spare) with "[] Hx Hw") as "H".
    { iApply quiet_release. }
    iMod (ArgsSlot.realize γ η site fields write (quiet γ η)
      (realize_action _ _ _ _ _ _) (src,spare) _ with "H") as (_) "[$ H]".
    iDestruct "H" as (t Hstep) "Hw". apply nested_exact in Hstep. by subst t.
  Qed.

  Lemma nested_set γ η :
    root γ spare -∗ state γ η seen borrowed None ==∗
    root γ spare ∗ state γ η assigned borrowed None.
  Proof. apply nested_set_at. Qed.

  Lemma lookup_at γ η ledger :
    state γ η seen ledger None ==∗ root γ spare ∗ state γ η seen (register ledger (Some spare)) None.
  Proof.
    iIntros "Hw".
    have Hsupport : BaselineSlot.supports site (Some spare) by left.
    iPoseProof (BaselineSlot.run_read site γ η slot (λ _,Some spare)
      seen ledger None Hsupport with "Hw") as "H".
    iMod (BaselineSlot.realize_read _ _ _ _ _ _ _ with "H") as (v) "(-> & $ & $)".
    done.
  Qed.

  Lemma lookup γ η :
    state γ η seen saved None ==∗ root γ spare ∗ state γ η seen borrowed None.
  Proof. apply lookup_at. Qed.

  Section Ledger.
    Variable base : gmultiset nat.
    Local Notation ready := (register base (Some payload)).
    Local Notation observed := (register ready (Some target)).

    (* The getter reference survives the nested setter. The temporary
       protecting owner.spare and the getter reference are released
       separately, followed by the payload itself. *)
    Theorem replace_at γ η :
      whole γ η active published ready None ==∗ whole γ η final disposed ready None.
    Proof.
      iIntros "Hw".
      iDestruct (RegisteredHeap.focus γ η site slot published ready None with "Hw")
        as "[Hw Hrest]".
      iMod (RegisteredContext.read γ η site slot published ready None with "Hw")
        as "[Hw Hget]".
      iMod (update γ η site slot published seen observed None None eq_refl with "[] Hw")
        as "Hw"; first done.
      iMod (lookup_at with "Hw") as "[Hspare Hw]".
      iMod (nested_set_at with "Hspare Hw") as "[Hspare Hw]".
      iMod (update γ η site slot assigned returned observed None (Some spare) eq_refl
        with "Hspare Hw") as "Hw".
      iMod (update γ η site slot returned disposed ready None (Some target) eq_refl
        with "Hget Hw") as "Hw".
      iModIntro. iApply (RegisteredHeap.focus γ η site slot disposed ready None). by iFrame.
    Qed.

    (* The callback can publish an additional edge in another slot
       before it returns its own temporary protection. *)
    Lemma finish_at γ η s :
      whole γ η (heap s (slot disposed)) disposed ready None -∗ root γ payload ==∗
        whole γ η (heap s (slot result)) result base None.
    Proof.
      rewrite !RegisteredHeap.focus. iIntros "[Hw Hrest] Hp".
      iMod (update γ η s slot disposed result base None (Some payload) eq_refl
        with "Hp Hw") as "Hw". by iFrame.
    Qed.

    Theorem invoke_at γ η :
      whole γ η active published ready None -∗ root γ payload ==∗
        whole γ η final result base None.
    Proof.
      iIntros "Hw Hp". iMod (replace_at γ η with "Hw") as "Hw".
      by iApply (finish_at γ η site with "Hw Hp").
    Qed.
  End Ledger.

  Theorem invoke γ η :
    whole γ η active published payload_root None -∗ root γ payload ==∗
      whole_state γ η final result.
  Proof. apply (invoke_at rs). Qed.

  Definition outcome twice keep :=
    decision twice keep ∧ replace fields Args src (Some target) original None (completion keep) ∧
    args fields (completion keep) src = expected keep.

  Definition finished γ η twice :=
    (retired γ old ∗ whole_state γ η final result ∗ ⌜guard twice⌝)%I.

  Theorem run_finalizer twice γ η :
    holding γ η twice ==∗ finished γ η twice.
  Proof.
    iIntros "H".
    iMod (prepared twice with "H") as "(Hold & Hw & Hx & Hguard)".
    iMod (invoke with "Hw Hx") as "Hw". by iFrame.
  Qed.

  Definition at_return γ η twice (keep : bool) :=
    if keep then holding γ η twice else finished γ η twice.

  Theorem completed twice keep :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ ⌜outcome twice keep⌝ ∗ at_return γ η twice keep.
  Proof.
    iMod (ArgsTeardown.install twice keep) as (γ η) "(Hcaller & %Hdec & H)".
    have Hout : outcome twice keep by split; last apply api.
    iExists γ,η. iFrame "Hcaller". iFrame (Hout).
    destruct keep; first done. by iApply run_finalizer.
  Qed.

  Lemma show_finish γ η twice keep :
    at_return γ η twice keep ==∗ finished γ η twice.
  Proof. destruct keep; first apply run_finalizer. by iIntros "$". Qed.

  (* The retained case releases the caller's original getter reference
     after returning. Both schedules then read the spare arguments. *)
  Theorem read_back twice keep :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ retired γ old ∗ ⌜outcome twice keep ∧ guard twice⌝ ∗
      root γ spare ∗ whole γ η final result (register rs (Some spare)) None.
  Proof.
    iMod (completed twice keep) as (γ η) "(Hcaller & %Hout & H)".
    iMod (show_finish γ η twice keep with "H") as "(Hdead & Hw & %Hguard)".
    iMod (RegisteredHeap.read γ η site slot result rs None with "Hw") as "[Hw Hspare]".
    iModIntro. iExists γ,η. iFrame "Hcaller Hdead Hspare Hw". by iPureIntro.
  Qed.

  Theorem collect twice keep :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ retired γ old ∗ retired γ payload ∗
      ⌜outcome twice keep ∧ guard twice⌝ ∗ RootRelease.observed γ η final rs None result.
  Proof.
    iMod (read_back twice keep) as (γ η) "(Hcaller & Hold & Hout & Hx & Hfacts & Hw)".
    iMod (RegisteredAlias.release γ final η result rs None (Some spare) with "Hw Hx") as "Hw".
    iMod (RootRelease.collect γ η final rs None result with "Hfacts Hw") as "(Hfacts & Hw & #Hdead)".
    destruct survives as (Hp & _).
    iModIntro. iExists γ,η. iFrame "Hcaller Hold Hout".
    iSplit; first by iApply (retired_member _ _ _ _ Hp with "Hdead").
    by iFrame.
  Qed.
End Callback.
