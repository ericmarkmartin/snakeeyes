From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields ContextEdge TraceAssignment.
From SnakeEyes.Iris Require Import Ownership Tracing.
From SnakeEyes.CAPI Require Import Binary Status HandleTable ExceptionSlot.
Require SnakeEyes.CAPI.TraceSlot.
From SnakeEyes.CPython Require Import Headers ExceptionSlotState
  ExceptionTraceFrame ExceptionTraceEntry ExceptionTraceState ExceptionTraceProfile.

Section Dispatch.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation src := (owner site).
  Local Notation self := (address tab src).
  Local Notation graph w := (ContextEdge.heap site (traceback (view m) w src)).
  Local Notation row := (trace_row site m tab).
  Local Notation physical := (slot_physical site m Trace tab outside row).
  Local Notation current := (ExceptionSlot.state γ η site m Trace physical).
  Local Notation arg := (TraceSlot.argument γ tab (λ _, emp%I)).
  Local Notation ptr := (TraceSlot.pointer tab).

  (* The proof of the action gets the complete state back after the
     checks. In particular the input can alias the old traceback. *)
  Theorem wp_trace_dispatch api e getter cls check w rs input (Φ : val -> iProp Σ) :
    trace_profile site m tab e cls check w ->
    traceback_entries api e -∗ trace_tests e getter -∗
    arg input -∗ current w rs None -∗
    (arg input -∗ current w rs None -∗
      trace_action site tab e (classify m check w input) Φ) -∗
    WP call_pair api self (ptr input) {{ Φ }}.
  Proof.
    iIntros (Hprofile) "Hapi Htests Harg Hw Hnext".
    iApply (wp_traceback_entry with "Hapi"). destruct input as [x|].
    - iAssert (⌜heap_closed (graph w) ∧ live (graph w) x⌝)%I as %[Hclosed [d Hx]].
      { iDestruct "Hw" as "[[ [Hs _] _] _]". iDestruct "Harg" as "(_ & Hx & _)".
        iDestruct (trace_valid with "Hs") as %[Hclosed _].
        iSplit; first done. by iApply (root_live with "Hs Hx"). }
      iDestruct "Hw" as "[Hs ((Hslot & Hheaders) & Hlow & Hhigh)]".
      iApply (trace_member_branch _ _ _ _ _ _ _ _ _ _ _ Hprofile Hclosed Hx
        with "Htests Hheaders").
      iIntros "Hheaders". iApply ("Hnext" with "Harg [Hs Hslot Hheaders Hlow Hhigh]"). by iFrame.
    - rewrite /traceback_branch decide_True; last done. by iApply ("Hnext" with "Harg Hw").
  Qed.

  Definition trace_result w rs input op v :=
    (arg input ∗ status_post (λ t err,current t rs err)
      (execute m src w op) v)%I.

  (* The reporter borrows the global cell and selected literal from
     the extra storage. Valid assignments leave that storage alone. *)
  Variable extra : iProp Σ.
  Definition trace_machine w rs err := (physical w rs err ∗ extra)%I.

  Definition trace_case e w rs input op :=
    (arg input -∗ current w rs None -∗ extra -∗
      trace_action site tab e op (λ v, |==> trace_result w rs input op v ∗ extra))%I.

  Theorem wp_trace_case api e getter cls check w rs input :
    trace_profile site m tab e cls check w ->
    traceback_entries api e -∗ trace_tests e getter -∗
    trace_case e w rs input (classify m check w input) -∗
    TraceSlot.writing γ η site m tab trace_machine (λ _, emp%I) api w rs input.
  Proof.
    iIntros (Hprofile) "Hapi Htests Hcase Hself Harg [Hs [Hphysical Hextra]]".
    iApply wp_fupd.
    iPoseProof (wp_trace_dispatch api e getter cls check w rs input
      (λ v, |==> trace_result w rs input (classify m check w input) v ∗ extra)%I Hprofile
      with "Hapi Htests Harg [$Hs $Hphysical] [Hcase Hextra]") as "Hrun".
    { iIntros "Harg Hw". by iApply ("Hcase" with "Harg Hw Hextra"). }
    iApply (wp_wand with "Hrun"). iIntros (v) "Hout".
    iMod "Hout" as "[[Harg (%out & %t & %Hstep & Hstate)] Hextra]". iModIntro.
    iFrame "Hself Harg". iExists out, t. iSplit.
    { iPureIntro. by apply (classify_exact m check src w input out t (proj1 Hprofile)). }
    destruct out; iDestruct "Hstate" as "[$ [$ $]]"; done.
  Qed.
End Dispatch.
