From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ContextActions ContextCases ArgsFinalizer
  ArgumentSwap ArgumentOrder ArgumentDisposal.
From SnakeEyes.Iris Require Import Ownership Collection.
From SnakeEyes.CAPI Require Import Unary HandleTable.
From SnakeEyes.CPython Require Import GCHeader GCReference GCLinks GCTrackFrame GCTrack
  ObjectDropType ObjectDrop TuplePushFrame TupleFreeFrame TupleDropCache ExactRoots
  ArgumentDropPlan ArgumentExactFields ArgumentDropQueue.
Require SnakeEyes.CPython.ObjectDropCode.

Local Open Scope Z_scope.

Section Callback.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation arg := (argument_cell tab).
  Local Notation current := (exact_state (W:=frame nat) γ η argument_outside argument_fixed ptr).

  Definition payload_finished order :=
    (retired γ payload ∗ current removed result (ledger order) None ∗ arg result)%I.

  Definition payload_context e push t interp b succ pred :=
    (tuple_threads push t interp (b-1) ∗ gc_tail succ pred ∗
      tracer_disabled (td_runtime e) ∗ destructor_slot (push_base push) (td_self e))%I.

  (* The callback gets the reduced thread budget, updated GC links
     and the committed exception field. Its cache bucket is checked
     when it returns, after any calls into the runtime. *)
  Definition payload_destructor e push t interp b succ pred n order P :=
    (∃ ty destroy, type_word (ptr payload) ty ∗ destructor_slot ty destroy ∗
      (type_word (ptr payload) ty -∗ destructor_slot ty destroy -∗
       payload_dying γ η tab order -∗ arg published -∗
       payload_context e push t interp b succ pred -∗
       WP call_ptr destroy (ptr payload) {{ _, payload_finished order ∗
         cache_ready push t interp (b-1) n P }}))%I.

  Lemma wp_payload_call dealloc e push t interp b succ pred n order P :
    fntbl_entry dealloc (ObjectDropCode.impl__Py_Dealloc (td_runtime e) (td_type e)) -∗
    fntbl_entry (td_type e) ObjectDropCode.impl_Py_TYPE -∗
    payload_destructor e push t interp b succ pred n order P -∗
    payload_dying γ η tab order -∗ arg published -∗
    payload_context e push t interp b succ pred -∗
    WP call_ptr dealloc (ptr payload) {{ _, payload_finished order ∗
      cache_ready push t interp (b-1) n P }}.
  Proof.
    iIntros "Hfn Hget (%ty & %destroy & Htype & Hslot & Hnext) Hdying Harg
      (Hthreads & Htail & Htrace & Htuple)".
    iApply (wp__Py_Dealloc _ _ _ _ _ _ None with "Hfn Hget Htype Hslot Htrace").
    iIntros "Htype Hslot Htrace".
    by iApply ("Hnext" with "Htype Hslot Hdying Harg [$Hthreads $Htail $Htrace $Htuple]").
  Qed.
End Callback.
