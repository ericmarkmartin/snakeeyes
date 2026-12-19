From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Errors ExceptionFields ContextEdge TraceAssignment.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import HandleTable ExceptionSlot.
Require SnakeEyes.CAPI.TraceSlot.
From SnakeEyes.CPython Require Import ExceptionSlotState ExceptionSlotDrop ExceptionSlotEffect
  ExceptionTraceFrame ExceptionTraceState ExceptionTraceDispatch ExceptionTraceCounts ExceptionTraceZero.

Section Commit.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation src := (owner site).
  Local Notation get w := (traceback (view m) w src).
  Local Notation row := (trace_row site m tab).
  Local Notation arg := (TraceSlot.argument γ tab (λ _, emp%I)).
  Local Notation last := (slot_final γ η site m Trace tab outside row).
  Local Notation dropped := (slot_after γ η site m Trace tab outside row).
  Local Notation result := (trace_result γ η site m tab outside).
  Local Notation action := (trace_case γ η site m tab outside).

  Lemma trace_commit_result w t rs input new :
    commit m Trace src new w t ->
    arg input -∗ dropped t rs None (get w) -∗
    result w rs input (Store new) (i2v 0 i32).
  Proof.
    iIntros (Hcommit) "Harg (%u & %Hdrop & Hu)".
    iFrame "Harg". iExists (Returned tt), u. iSplit; last by iFrame.
    iPureIntro. split; first done. by exists t.
  Qed.

  Lemma trace_commit extra e inc immortal dealloc w t rs input new :
    (∀ x, new = Some x -> input = Some x) ->
    commit m Trace src new w t ->
    traceback_references e inc immortal dealloc -∗
    quiet_drop site m Trace row t None (get w) -∗
    last dealloc (get w) t rs None (dropped t rs None (get w)) -∗
    action extra e w rs input (Store new).
  Proof.
    iIntros (Hselect Hcommit) "Hrefs Hquiet Hlast Harg Hw Hextra".
    have Ht : get t = new := proj1 (proj2 Hcommit).
    iPoseProof (slot_finish with "Hquiet Hlast") as "Hfinish".
    destruct new as [x|].
    - specialize (Hselect x eq_refl). subst input.
      iApply (trace_store_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht
        with "Hrefs Harg Hw Hfinish").
      iIntros "Harg Hdrop". iMod "Hdrop" as "Hdrop". iModIntro. iFrame "Hextra".
      by iApply (trace_commit_result w t rs (Some x) (Some x) Hcommit with "Harg Hdrop").
    - iApply (trace_clear_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ht
        with "Hrefs Hw Hfinish").
      iIntros "Hdrop". iFrame "Hextra". by iApply (trace_commit_result w t rs input None Hcommit with "Harg Hdrop").
  Qed.
End Commit.
