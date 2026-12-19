From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Tracing ExceptionFields ContextEdge
  CacheProgram ContextActions ContextCases ReleasePath.
From SnakeEyes.Iris Require Import Contract Ownership Collection RootList ExtendedCoverage
  CountedTransition RegisteredContext RootRelease.
Require SnakeEyes.Iris.RegisteredAlias SnakeEyes.Iris.ContextActions SnakeEyes.Iris.ReleasePath.
From SnakeEyes.Runtime Require Import TraceFinalizer.

Section Callback.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Definition state γ η h (w : frame nat) entries :=
    (group_facts γ (records h) ∗ counted γ h η w entries None)%I.
  Local Notation loaded γ η keep :=
    (state γ η installed published (register (guarded keep) (Some traceback_id))).
  Local Notation suspended γ η := (state γ η waiting published (guarded true)).
  Local Notation pending γ η := (state γ η active published (register rs (Some payload))).
  Local Notation done_state γ η := (state γ η cleared result rs).

  Lemma publish γ η keep :
    root γ target -∗ state γ η before receiver (guarded keep) ==∗
      root γ target ∗ loaded γ η keep ∗ root γ traceback_id.
  Proof.
    iIntros "Ht [Hfacts Hw]".
    iMod (RegisteredAlias.copy γ before η receiver (guarded keep) None (Some target)
      with "Ht Hw") as "($ & Hnew & Hw)".
    iDestruct (Iris.ContextEdge.focus γ slot (current receiver) with "Hfacts") as "[Hd Hrest]".
    iMod (exchange γ η slot current receiver published (guarded keep) None (Some target)
      eq_refl with "[Hw Hd] Hnew") as "[[Hw Hd] $]"; first by iSplitL "Hw".
    iModIntro. iSplitR "Hw"; last done.
    rewrite /installed Iris.ContextEdge.focus. by iFrame.
  Qed.

  Lemma direct γ η :
    loaded γ η false -∗ root γ traceback_id ==∗ pending γ η ∗ root γ payload.
  Proof.
    iIntros "[Hfacts Hw] Htb".
    iMod (Iris.ReleasePath.transfer_counted γ η installed published rs None
      traceback_id [0;0] payload active chain with "Hfacts Hw Htb") as "(Hfacts & Hw & $)".
    by iFrame.
  Qed.

  (* The old traceback is dying in both runs. Here the frame itself
     has an independent root. Dropping the edge owned by the traceback
     therefore leaves one occurrence and cannot invoke the payload. *)
  Lemma pause γ η :
    loaded γ η true -∗ root γ traceback_id ==∗ suspended γ η.
  Proof.
    iIntros "[Hfacts Hw] Htb".
    destruct first as (_ & Htb & Hafter & _).
    iMod (Iris.ReleasePath.move_counted γ η installed published (guarded true) None
      traceback_id trace 0 locals_id Htb eq_refl with "Hfacts Hw Htb") as "(Hfacts & Hw & Hl)".
    iEval (rewrite Hafter) in "Hfacts Hw".
    iMod (RegisteredAlias.release γ waiting η published (guarded true) None (Some locals_id)
      with "Hw Hl") as "Hw". by iFrame.
  Qed.

  Lemma resume γ η :
    suspended γ η -∗ root γ locals_id ==∗ pending γ η ∗ root γ payload.
  Proof.
    iIntros "[Hfacts Hw] Hl".
    iMod (Iris.ReleasePath.transfer_counted γ η waiting published rs None
      locals_id [0] payload active delayed with "Hfacts Hw Hl") as "(Hfacts & Hw & $)".
    by iFrame.
  Qed.

  (* Both routes now own the same temporary reference to the dying
     payload. Its finalizer reads the published traceback, clears the
     edge and releases its separate getter reference. *)
  Theorem invoke γ η :
    pending γ η -∗ root γ payload ==∗ done_state γ η.
  Proof.
    iIntros "[Hfacts Hw] Hp".
    iDestruct (Iris.ContextEdge.focus γ ready (current published) with "Hfacts") as "[Hd Hrest]".
    iPoseProof (Iris.ContextActions.run_finalize γ η ready payload published rs None
      with "Hp [Hw Hd]") as "H"; first by iSplitL "Hw".
    iMod (Iris.ContextActions.realize_finalize γ η ready payload _ with "H") as (_) "[Hw Hd]".
    iModIntro. iSplitR "Hw"; last done.
    rewrite /cleared Iris.ContextEdge.focus. by iFrame.
  Qed.

  Definition inputs_for (keep : bool) := if keep then locals_id :: callers else callers.
  Definition held_frame γ (keep : bool) := if keep then root γ locals_id else emp%I.

  Lemma prepare keep :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ held_frame γ keep ∗
      loaded γ η keep ∗ root γ traceback_id.
  Proof.
    have Hlive : rooted before (occurrences (inputs_for keep)).
    { destruct keep; [exact retained_inputs|exact inputs]. }
    have Hroots : occurrences (inputs_for keep) = guarded keep.
    { destruct keep; last done.
      by rewrite /occurrences /inputs_for list_to_set_disj_cons /guarded /register comm_L. }
    iMod (initialized before (inputs_for keep) receiver closed Hlive)
      as (γ η) "(Hfacts & Hcaller & Hw)".
    iEval (rewrite Hroots) in "Hw".
    iAssert (held_frame γ keep ∗ list_roots γ callers)%I with "[Hcaller]"
      as "[Hframe Hcaller]".
    { destruct keep; last by iFrame. by rewrite /inputs_for list_roots_cons. }
    iEval (rewrite /callers !list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "(Hsrc & Htarget & Hnone)".
    iMod (publish γ η keep with "Htarget [Hfacts Hw]") as "(Ht & H & Htb)"; first by iFrame.
    iModIntro. iExists γ,η. iFrame "Hframe H Htb". by rewrite /callers !list_roots_cons; iFrame.
  Qed.

  (* The setter returns the same success code in both runs. The
     caller holding the old frame sees the new traceback still set. *)
  Definition at_return γ η (keep : bool) :=
    if keep then (root γ locals_id ∗ suspended γ η)%I else done_state γ η.

  Definition setter_outcome keep :=
    set_trace fields src receiver (Some target) (Returned tt) (TraceFinalizer.finish keep) ∧
    current (TraceFinalizer.finish keep) = (if keep then Some target else None).

  Lemma matches keep : setter_outcome keep.
  Proof. split; first apply assign. by destruct keep; vm_compute. Qed.

  Theorem completed keep :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ ⌜setter_outcome keep⌝ ∗ at_return γ η keep.
  Proof.
    iMod (prepare keep) as (γ η) "(Hcaller & Hframe & Hw & Htb)".
    iExists γ,η. iFrame "Hcaller". have Hout := matches keep. iFrame (Hout).
    destruct keep.
    - iMod (pause with "Hw Htb") as "Hw". iModIntro. by iFrame.
    - iMod (direct with "Hw Htb") as "[Hw Hp]". by iApply (invoke with "Hw Hp").
  Qed.

  Theorem converge (keep : bool) :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ ⌜setter_outcome keep⌝ ∗ done_state γ η.
  Proof.
    iMod (completed keep) as (γ η) "(Hcaller & Hout & H)".
    iExists γ,η. iFrame "Hcaller Hout". destruct keep; last done.
    iDestruct "H" as "[Hframe Hw]".
    iMod (resume with "Hw Hframe") as "[Hw Hp]". by iApply (invoke with "Hw Hp").
  Qed.

  Theorem collect (keep : bool) :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ ⌜setter_outcome keep⌝ ∗ Ownership.retired γ traceback_id ∗
      Ownership.retired γ locals_id ∗ Ownership.retired γ payload ∗ observed γ η cleared rs None result.
  Proof.
    iMod (converge keep) as (γ η) "(Hcaller & Hout & Hfacts & Hw)".
    iMod (RootRelease.collect γ η cleared rs None result with "Hfacts Hw") as "(Hfacts & Hw & #Hdead)".
    destruct TraceFinalizer.retired as (Htb & Hframe & Hp & _).
    iModIntro. iExists γ,η. iFrame "Hcaller Hout".
    iSplit; first by iApply (retired_member _ _ _ _ Htb with "Hdead").
    iSplit; first by iApply (retired_member _ _ _ _ Hframe with "Hdead").
    iSplit; first by iApply (retired_member _ _ _ _ Hp with "Hdead").
    by iFrame.
  Qed.
End Callback.
