From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Length.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields SizeCode SizeDispatch Thread NoMemoryCode
  NoMemoryGuard NoMemoryApi GCTrackFrame ReserveState ReservePool ReserveHeap.
From SnakeEyes.Examples.ListPop Require Import Code Proof.

(* PyObject_Size reads the real sequence table. Its selected sq_length
   invokes PyErr_NoMemory. The reserve, indicator and interpreter fields
   are the same ones used by the CPython list operations. *)
Section Rejected.
  Context `{!refinedcG Σ}.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.

  Definition reject_entries env size fn : iProp Σ :=
    (∃ api helper xdec dec inc init,
      fntbl_entry size (size_body ObjectSize env) ∗
      fntbl_entry (py_type env) SizeCode.impl_Py_TYPE ∗
      fntbl_entry (fn_loc fn) (impl_client_reject_length api) ∗
      fntbl_entry api (impl_PyErr_NoMemory helper (get_thread c)) ∗
      reporter o helper xdec dec ∗ reserve_code o c d inc init)%I.

  Variable t interp cls mt : loc.
  Local Notation pool := (reserve_heap o c d t interp cls mt).

  Theorem wp_rejected_size env size fn p R w :
    reject_entries env size fn -∗ method_access SeqMethods p (Some fn) R -∗
    pool w None -∗
    WP call_ptr size p {{ v, ⌜val_to_Z v ssize_t = Some (-1)%Z⌝ ∗
      R ∗ pool (consume_reserve w) (Some (selected_error interp w)) }}.
  Proof.
    iIntros "Hentries Haccess Hw".
    iDestruct "Hentries" as (api helper xdec dec inc init)
      "(Hsize & Htype & Hfn & Hapi & Hreport & #Hcode)".
    iApply (wp_size_dispatch ObjectSize env size p (Some fn) R
      with "Htype Hsize Haccess"). iIntros "HR".
    iApply (wp_wand with "[Hfn Hapi Hreport HR Hw]").
    { iApply (wp_reject_length _ _ _ (R ∗ recovered o c d t interp cls mt w)%I with "Hfn").
      iPoseProof "Hcode" as "[(_ & _ & _ & #Hget) _]".
      iPoseProof (wp__PyThreadState_GET pool with "Hget []") as "#Hthread".
      { iApply reserve_thread_access. }
      iApply (wp_thread_forward with "Hapi Hthread Hw"). iIntros "Hw".
      iPoseProof (wp_report_reserve with "Hreport Hcode Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). by iIntros (r) "[_ $]". }
    iIntros (v) "[%Hv H]". iSplit; first by iPureIntro; exists (-1)%Z.
    by iFrame.
  Qed.
End Rejected.
