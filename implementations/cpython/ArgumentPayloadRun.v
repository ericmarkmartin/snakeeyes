From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ContextActions ContextCases ExceptionFields
  ArgsFinalizer ArgumentSwap ArgumentOrder.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Memory HandleTable.
From SnakeEyes.CPython Require Import ReleaseCode GCHeader GCParticipation ExceptionFieldPromote
  ExceptionArgsWrite ArgumentDropQueue ArgumentExactFields ArgumentPayload ArgumentPayloadAccess
  ArgumentPayloadDealloc ArgumentPayloadFinalize ArgumentPayloadRelease ArgumentPayloadFree.

Local Open Scope Z_scope.

Section Body.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Variable e : payload_env.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Local Notation ptr := (address tab).

  (* No logical last-reference assumption is required after reentry.
     The installed spare and all remaining roots are known at that point. *)
  Theorem wp_payload_destroy get set drop code cast inc xdec dealloc ty flags order :
    have_gc flags = false ->
    payload_entries e get set drop inc -∗
    exception_reads Args get code -∗ args_writes set cast inc xdec dealloc -∗
    fntbl_entry drop (impl_Py_DecRef xdec) -∗ free_api token ObjectDomain (ap_free e) -∗
    token ObjectDomain (ptr payload) 40 -∗ type_word (ptr payload) ty -∗
    payload_class e ty flags -∗ payload_words (ptr payload) (ptr src) (ptr target) (ptr spare) -∗
    payload_dying γ η tab order -∗ argument_cell tab published -∗
    WP call_ptr (ap_destroy e) (ptr payload) {{ _,
      payload_finished γ η tab order ∗ payload_class e ty flags }}.
  Proof.
    iIntros (Hgc) "#Hentry Hget #Hset #Hdrop Hfree Hticket Htype Hclass Hwords Hdying Hrow".
    iPoseProof "Hentry" as "[#Hdestroy _]".
    iApply (wp_payload_dealloc with "Hdestroy"). iApply wp_fupd.
    iPoseProof (wp_argument_finalize e γ η tab get set drop code cast inc xdec dealloc ty flags
      order Hgc with "Hentry Hget Hset Hdrop Htype Hclass Hwords Hdying Hrow") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hw & Htype & Hclass & Hwords & Hrow)".
    iPoseProof "Hset" as "(_ & _ & _ & #Hdec)".
    iMod (payload_release γ η tab drop xdec dealloc (ap_free e) order (payload_class e ty flags)
      with "Hdrop Hdec Hw Hrow Hwords [Hfree Hticket Htype Hclass]") as "H".
    - iIntros "Hzero Hwords".
      iPoseProof (wp_payload_free token (ap_free e) (ptr payload) ty (ptr src) (ptr target)
        (ptr spare) with "Hfree Hticket Hzero Htype Hwords") as "H".
      iApply (wp_wand with "H"). by iIntros (_) "_".
    - iModIntro. iExists 0. iSplit; first done. done.
  Qed.
End Body.
