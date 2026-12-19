From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Tracing Errors ExceptionFields ContextEdge
  CacheProgram ContextActions ContextCases.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase RootList Collection
  RegisteredContext ExtendedCoverage RootRelease ExceptionFields.
Require SnakeEyes.Iris.GetterSweep.
Require SnakeEyes.Iris.RegisteredAlias SnakeEyes.Iris.RegisteredTake SnakeEyes.Iris.ContextActions
  SnakeEyes.Iris.ExceptionSlot SnakeEyes.Iris.TraceAssignment SnakeEyes.Iris.TraceDiagnostic.
From SnakeEyes.Runtime Require Import TraceCases.

Section Client.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Local Notation state γ η := (storage γ η here current).
  Local Notation held γ := (accepted_ref (root γ)).
  Local Notation quiet γ η := (Iris.ContextActions.quiet γ η here).
  Local Notation diagnose γ η := (TraceDiagnostic.raise γ η here fields TraceCases.error).
  Definition setter γ η := TraceAssignment.entry γ η here fields check write
    (quiet γ η) (diagnose γ η).

  Lemma releases γ η :
    ⊢ ExceptionSlot.release_spec γ η here fields Trace (quiet γ η).
  Proof.
    iIntros "!>" (w rs err x) "Hx Hw".
    iPoseProof (Iris.ContextActions.run_quiet γ η here x w rs err with "Hx Hw") as "H".
    iApply (run_wand (quiet γ η) with "H"). iIntros (_) "Hw".
    iExists (release x err w). by iFrame.
  Qed.

  Lemma diagnostic γ η :
    ⊢ TraceAssignment.diagnostic γ η here fields (diagnose γ η).
  Proof.
    apply TraceDiagnostic.implements. intros why w.
    split; first apply diagnostics. by repeat split.
  Qed.

  Lemma commits : TraceAssignment.commits here fields check write.
  Proof. intros w input v _ _. apply commit_trace. Qed.

  Theorem implements γ η :
    ⊢ set_trace_spec fields (ExceptionSlot.visible γ η here fields Trace)
      (TraceAssignment.receiver γ here) (TraceAssignment.argument γ) (setter γ η).
  Proof.
    have Hid : ExceptionSlot.identifies here fields.
    { intros w e. change (instance_of (view fields) w src = Some e -> e = src).
      rewrite identifies. by intros [= <-]. }
    iApply (TraceAssignment.set_ok γ η here fields check write (quiet γ η) (diagnose γ η)
      Hid accurate commits with "[] []").
    - iApply releases.
    - iApply diagnostic.
  Qed.

  (* The ledger is the same on either exit. A rejection installs
     precisely one independent indicator root for its diagnostic. *)
  Lemma perform γ η w rs input out t :
    TraceCases.step w input = (out,t) ->
    held γ input -∗ state γ η w rs None ==∗
    held γ input ∗ state γ η t rs (pending_error out).
  Proof.
    iIntros (Hout) "Hi Hw".
    iPoseProof (TraceAssignment.run_assignment γ η here fields check write
      (quiet γ η) (diagnose γ η) w rs input accurate commits (identifies w)
      with "[] [] Hi Hw") as "H"; [iApply releases|iApply diagnostic|].
    iMod (TraceAssignment.realize γ η here fields check write (quiet γ η) (diagnose γ η)
      (Iris.ContextActions.realize_quiet γ η here) (TraceDiagnostic.realize _ _ _ _ _)
      (Some src,input) _ with "H") as (r) "[$ H]".
    iDestruct "H" as (u Hr) "Hw".
    apply exact_step in Hr. rewrite Hout in Hr. by inversion Hr; subst.
  Qed.

  Lemma recover γ η w rs x :
    state γ η w rs (Some x) ==∗ state γ η w rs None.
  Proof.
    iIntros "[Hw $]".
    iMod (RegisteredTake.transfer γ _ η w rs (Some x) with "Hw") as "[Hx Hw]".
    by iApply (RegisteredAlias.release with "Hw Hx").
  Qed.

  Local Notation rs := (roots callers).
  Local Notation holding γ η :=
    (GetterSweep.retained γ η cleared_heap TraceCases.cleared (roots reserve)
      None (Some traceback_id)).

  (* Start from the same traceback as the borrowed input. Two failures
     and recoveries preserve the installed edge. A Python None then
     clears it while the original caller occurrence is still retained. *)
  Theorem roundtrip :
    ⊢ |==> ∃ γ η,list_roots γ reserve ∗ holding γ η.
  Proof.
    iMod (initialized initial_heap callers original closed inputs)
      as (γ η) "(Hfacts & Hcaller & Hw)".
    iDestruct (Iris.ContextEdge.focus γ here (current original) with "Hfacts") as "[Hd Hrest]".
    iEval (rewrite /callers /reserve !list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "(Htb & Hsrc & Hnone & Hargs & Herrors)".
    destruct cases as (Hset & Hnull & Hbad & Hclear).
    iMod (perform γ η original rs (Some traceback_id) _ _ Hset with "Htb [Hw Hd]")
      as "[Htb Hw]"; first by iSplitL "Hw".
    iMod (perform γ η assigned rs None _ _ Hnull with "[] Hw") as "[_ Hw]"; first done.
    iMod (recover γ η assigned rs old with "Hw") as "Hw".
    iMod (perform γ η assigned rs (Some args_id) _ _ Hbad with "Hargs Hw") as "[Hargs Hw]".
    iMod (recover γ η assigned rs next with "Hw") as "Hw".
    iMod (perform γ η assigned rs (Some singleton) _ _ Hclear with "Hnone Hw")
      as "[Hnone [Hw Hd]]".
    have Hrs : rs = register (roots reserve) (Some traceback_id).
    { by rewrite /callers /roots /register list_to_set_disj_cons comm_L. }
    iEval (rewrite Hrs) in "Hw".
    iMod (GetterSweep.collect γ η cleared_heap TraceCases.cleared (roots reserve) None
      (Some traceback_id) with "Htb [Hd Hrest] Hw") as "H".
    { rewrite /cleared_heap Iris.ContextEdge.focus. by iFrame. }
    iModIntro. iExists γ,η. iFrame "H". by rewrite /reserve !list_roots_cons; iFrame.
  Qed.

  Theorem relinquish :
    ⊢ |==> ∃ γ η,list_roots γ reserve ∗ retired γ traceback_id ∗ retired γ locals_id ∗
      observed γ η cleared_heap (roots reserve) None TraceCases.cleared.
  Proof.
    iMod roundtrip as (γ η) "[Hcaller H]".
    iMod (GetterSweep.release with "H") as "[Hw #Hdead]".
    iDestruct "Hw" as "(Hfacts & Hw & #Hremoved)".
    destruct gone as (Htb & Hl & _).
    iModIntro. iExists γ,η. iFrame "Hcaller".
    iSplit; first by iApply (retired_member _ _ _ _ Htb with "Hremoved").
    iSplit; first by iApply (retired_member _ _ _ _ Hl with "Hremoved").
    by iFrame.
  Qed.
End Client.
