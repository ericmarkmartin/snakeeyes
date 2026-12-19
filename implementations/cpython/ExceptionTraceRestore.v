From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors CacheProgram ExceptionFields ContextEdge TraceAssignment.
From SnakeEyes.Iris Require Import Ownership OperatorPhase CountedGraph RegisteredRoots.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import Unary Binary HandleTable HandleDrop ExceptionSlot.
From SnakeEyes.CPython Require Import ReferenceWrappers ReleaseCode DropContinuation
  ExceptionFieldPromote ExceptionSlotState ExceptionSlotDrop ExceptionSlotGuard
  ExceptionTraceFrame ExceptionTraceState ExceptionTraceProfile ExceptionTraceCounts ExceptionTraceGuard
  ExceptionTraceAlias.
From SnakeEyes.Examples.Fields Require Import Code.

Section Restore.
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
  Local Notation none := (none_object (view m)).
  Local Notation get w := (traceback (view m) w src).
  Local Notation row := (trace_row site m tab).
  Local Notation physical := (slot_physical site m Trace tab outside row).
  Local Notation current w rs := (ExceptionSlot.state γ η site m Trace physical w rs None).
  Local Notation own x := (ExceptionSlot.owned γ tab (λ _, emp%I) (ptr x) x).

  (* Even when the exception owns the only reference to its traceback,
     the getter keeps the target alive across Python None and a second
     read. Reinstall the identical pointer and release the temporary. *)
  Theorem wp_trace_restore fetch put drop reader writer code e getter cls check
      inc immortal dealloc w t rs x :
    get w = Some x -> get t = None -> check t x = true ->
    trace_profile site m tab e cls check w -> trace_profile site m tab e cls check t ->
    fntbl_entry fetch (impl_client_trace reader) -∗
    fntbl_entry put (impl_client_set_trace writer) -∗
    fntbl_entry drop (impl_Py_DecRef (tb_xdec e)) -∗
    exception_reads Trace reader code -∗ traceback_entries writer e -∗ trace_tests e getter -∗
    traceback_references e inc immortal dealloc -∗
    own src -∗ own none -∗ current w rs -∗
    WP call_ptr fetch (ptr src) {{ v, ⌜v = val_of_loc (ptr x)⌝ ∗
      WP call_pair put (ptr src) (ptr none) {{ a, ⌜a = i2v 0 i32⌝ ∗
        WP call_ptr fetch (ptr src) {{ empty, ⌜val_to_loc empty = Some NULL_loc⌝ ∗
          WP Call (Val put) [Val (ptr src); Val v] {{ b, ⌜b = i2v 0 i32⌝ ∗
            WP Call (Val drop) [Val v] {{ _, own src ∗ own none ∗ current w rs }} }} }} }} }}.
  Proof.
    iIntros (Hget Hempty Hcheck Hw Ht) "#Hfetch #Hput Hrelease #Hread #Hwrite #Htest
      #Hrefs Hself Hnone Hw".
    iPoseProof (wp_trace_held γ η site m tab outside fetch reader code w rs _ Hget
      with "Hfetch Hread Hself Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(-> & Hx & Hself & Hw)".
    iSplit; first done. iApply (wp_forward_pair with "Hput").
    have Hclear : classify m check w (Some none) = Store (get t)
      by rewrite Hempty; apply clear; apply Hw.
    have Hsafe : slot_protected site m Trace outside (get w) t (register rs (Some x)) None.
    { intros y Hy. left. rewrite Hget in Hy. injection Hy as <-.
      rewrite register_indicator /register. multiset_solver. }
    iPoseProof (wp_trace_change γ η site m tab outside writer e getter cls check inc immortal
      dealloc w t _ _ Hw Hclear Hsafe with "Hwrite Htest Hrefs Hnone Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (a) "($ & Hnone & Ht)".
    iPoseProof (wp_trace_known γ η site m tab outside fetch reader code t _ _ Hempty
      with "Hfetch Hread Hself Ht") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (empty) "($ & _ & Hself & Ht)".
    iApply (wp_forward_pair with "Hput").
    have Hsel : classify m check t (Some x) = Store (get w) by rewrite /classify Hcheck Hget.
    iPoseProof (wp_trace_change γ η site m tab outside writer e getter cls check inc immortal
      dealloc t w (register rs (Some x)) x Ht Hsel ltac:(rewrite Hempty; intros ?; discriminate)
      with "Hwrite Htest Hrefs Hx Ht") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (b) "($ & Hx & Hw)".
    iPoseProof (wp_trace_return γ η site m tab outside drop e inc immortal dealloc w rs _ Hget
      with "Hrelease Hrefs Hx Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (_) "Hw". by iFrame.
  Qed.
End Restore.
