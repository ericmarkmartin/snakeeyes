From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors CacheProgram ExceptionFields ContextEdge TraceAssignment.
From SnakeEyes.Iris Require Import Ownership OperatorPhase CountedGraph RegisteredRoots.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import Unary Binary HandleTable HandleDrop ExceptionSlot.
From SnakeEyes.CPython Require Import ReferenceWrappers ReleaseCode DropContinuation
  ExceptionFieldPromote ExceptionSlotState ExceptionSlotDrop ExceptionSlotGuard
  ExceptionTraceFrame ExceptionTraceState ExceptionTraceProfile ExceptionTraceCounts ExceptionTraceGuard.
From SnakeEyes.Examples.Fields Require Import Code.

Section Alias.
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

  Lemma wp_trace_known fetch reader code w rs value :
    get w = value ->
    fntbl_entry fetch (impl_client_trace reader) -∗ exception_reads Trace reader code -∗
    own src -∗ current w rs -∗ WP call_ptr fetch (ptr src) {{ v,
      ⌜val_to_loc v = Some (location tab value)⌝ ∗ accepted_ref (root γ) value ∗
      own src ∗ current w (register rs value) }}.
  Proof.
    iIntros (Hget) "Hfetch Hread Hself Hw".
    iApply (wp_forward_ptr with "Hfetch").
    iPoseProof (wp_PyException_GetTraceback site m tab γ η outside reader code w rs None
      with "Hread Hself Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(Hself & Hx & Hw)".
    rewrite -Hget. iEval (rewrite slot_optional) in "Hx". iDestruct "Hx" as "[$ $]". by iFrame.
  Qed.

  Lemma wp_trace_held fetch reader code w rs x :
    get w = Some x ->
    fntbl_entry fetch (impl_client_trace reader) -∗ exception_reads Trace reader code -∗
    own src -∗ current w rs -∗ WP call_ptr fetch (ptr src) {{ v,
      ⌜v = val_of_loc (ptr x)⌝ ∗ own x ∗ own src ∗ current w (register rs (Some x)) }}.
  Proof.
    iIntros (Hget) "Hfetch Hread Hself Hw".
    iPoseProof (wp_trace_known fetch reader code w rs _ Hget
      with "Hfetch Hread Hself Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hx & Hself & Hw)".
    change (val_to_loc v = Some (ptr x)) in Hv.
    destruct (val_of_to_loc _ _ Hv) as [->|[_ Hbad]]; last first.
    { exfalso. apply (nonnull tab x). by rewrite Hbad. }
    by iFrame.
  Qed.

  Lemma wp_trace_return drop e inc immortal dealloc w rs x :
    get w = Some x ->
    fntbl_entry drop (impl_Py_DecRef (tb_xdec e)) -∗
    traceback_references e inc immortal dealloc -∗
    own x -∗ current w (register rs (Some x)) -∗
    WP call_ptr drop (ptr x) {{ _, current w rs }}.
  Proof.
    iIntros (Hget) "Hrelease (_ & _ & Hxdec & Hdec & Hbit) (_ & Hx & _) Hw".
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc _) with "Hrelease").
    iApply (wp_slot_drop γ η site m Trace tab outside row (tb_xdec e) dealloc w rs None
      (Some x) _ (current w rs) (val_to_of_loc _) with "[Hxdec Hdec Hbit] Hx Hw []").
    - iExists (tb_dec e), immortal. by iFrame.
    - iSplit; last by iIntros "$". iApply slot_no_final. rewrite -Hget.
      apply (slot_reinstalled site m Trace outside w).
  Qed.

  (* Copy the traceback back into its own field. The getter root
     protects the old value, and the restored edge protects the root. *)
  Theorem wp_trace_alias fetch put drop reader writer code e getter cls check inc immortal dealloc w rs x :
    get w = Some x -> check w x = true -> trace_profile site m tab e cls check w ->
    fntbl_entry fetch (impl_client_trace reader) -∗
    fntbl_entry put (impl_client_set_trace writer) -∗
    fntbl_entry drop (impl_Py_DecRef (tb_xdec e)) -∗
    exception_reads Trace reader code -∗ traceback_entries writer e -∗ trace_tests e getter -∗
    traceback_references e inc immortal dealloc -∗ own src -∗ current w rs -∗
    WP call_ptr fetch (ptr src) {{ v,
      ⌜v = val_of_loc (ptr x)⌝ ∗ WP Call (Val put) [Val (ptr src); Val v] {{ z,
        ⌜z = i2v 0 i32⌝ ∗ WP Call (Val drop) [Val v] {{ _, own src ∗ current w rs }} }} }}.
  Proof.
    iIntros (Hget Hcheck Hprofile) "Hfetch Hput Hrelease Hread Hwrite Htest #Hrefs Hself Hw".
    iPoseProof (wp_trace_held fetch reader code w rs _ Hget
      with "Hfetch Hread Hself Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(-> & Hx & Hself & Hw)".
    iSplit; first done. iApply (wp_forward_pair with "Hput").
    have Hsel : classify m check w (Some x) = Store (get w) by rewrite /classify Hcheck Hget.
    iPoseProof (wp_trace_change γ η site m tab outside writer e getter cls check inc immortal dealloc
      w w _ x Hprofile Hsel (slot_reinstalled site m Trace outside w _ _)
      with "Hwrite Htest Hrefs Hx Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (z) "($ & Hx & Hw)".
    iPoseProof (wp_trace_return drop e inc immortal dealloc w rs _ Hget
      with "Hrelease Hrefs Hx Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). by iIntros (_) "$".
  Qed.
End Alias.
