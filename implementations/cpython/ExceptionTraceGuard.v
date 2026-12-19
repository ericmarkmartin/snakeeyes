From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields ContextEdge TraceAssignment.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Binary HandleTable ExceptionSlot.
Require SnakeEyes.CAPI.TraceSlot.
From SnakeEyes.CPython Require Import ExceptionSlotState ExceptionSlotGuard
  ExceptionTraceFrame ExceptionTraceState ExceptionTraceProfile ExceptionTraceDispatch
  ExceptionTraceCounts ExceptionTraceZero.

Section Guard.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab).
  Local Notation get w := (traceback (view m) w src).
  Local Notation row := (trace_row site m tab).
  Local Notation physical := (slot_physical site m Trace tab outside row).
  Local Notation current := (ExceptionSlot.state γ η site m Trace physical).
  Local Notation own x := (ExceptionSlot.owned γ tab (λ _, emp%I) (ptr x) x).

  (* Either the caller holds the old target across the store or the
     surviving edges and external references already protect it. *)
  Theorem wp_trace_change api e getter cls check inc immortal dealloc w t rs x :
    trace_profile site m tab e cls check w ->
    classify m check w (Some x) = Store (get t) ->
    slot_protected site m Trace outside (get w) t rs None ->
    traceback_entries api e -∗ trace_tests e getter -∗
    traceback_references e inc immortal dealloc -∗ own x -∗ current w rs None -∗
    WP call_pair api (ptr src) (ptr x) {{ v,
      ⌜v = i2v 0 i32⌝ ∗ own x ∗ current t rs None }}.
  Proof.
    iIntros (Hprofile Hselect Hsafe) "Hapi Htest Hrefs Hx Hw".
    iApply wp_fupd.
    iPoseProof (wp_trace_dispatch γ η site m tab outside api e getter cls check w rs (Some x)
      (λ v, |==> ⌜v = i2v 0 i32⌝ ∗ own x ∗ current t rs None)%I Hprofile
      with "Hapi Htest Hx Hw [Hrefs]") as "H"; last by iApply (wp_wand with "H"); iIntros (v) "> $".
    iIntros "Hx Hw". rewrite Hselect.
    destruct (get t) as [y|] eqn:Ht.
    - apply (selected m check w (Some x) y) in Hselect. injection Hselect as <-.
      iApply (trace_store_counts γ η site m tab outside e inc immortal dealloc w t rs x
        (current t rs None) _ Ht with "Hrefs Hx Hw []").
      + iSplit; last by iIntros "$". by iApply slot_no_final.
      + iIntros "Hx Ht". iModIntro. by iFrame.
    - iApply (trace_clear_counts γ η site m tab outside e inc immortal dealloc w t rs
        (current t rs None) _ Ht with "Hrefs Hw []").
      + iSplit; last by iIntros "$". by iApply slot_no_final.
      + iIntros "Ht". by iFrame.
  Qed.
End Guard.
