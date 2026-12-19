From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ContextActions ContextCases ExceptionFields
  ArgsFinalizer ArgumentSwap.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Memory HandleTable.
From SnakeEyes.CPython Require Import ReleaseCode GCHeader GCReference GCParticipation GCTrackFrame
  ObjectDropType TuplePushFrame TupleFreeFrame TupleReturnCache TupleDropCache
  ExceptionFieldPromote ExceptionArgsWrite ArgumentPayload ArgumentPayloadAccess
  ArgumentPayloadFinalize ArgumentPayloadRun.

Local Open Scope Z_scope.

Section Cache.
  Context `{!refinedcG Σ}.
  Variable e : tuple_drop.
  Variable push : tuple_push.
  Variable py : payload_env.
  Variable succ pred ty : loc.
  Variable flags k : Z.
  Variable head : loc.

  Definition payload_remainder (k' : Z) (head' : loc) :=
    (⌜k' = k ∧ head' = head⌝ ∗ gc_tail succ pred ∗ tracer_disabled (td_runtime e) ∗
     destructor_slot (push_base push) (td_self e) ∗
     destructor_slot ty (ap_destroy py) ∗ payload_class py ty flags)%I.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable tab : table nat.
  Local Notation ptr := (address tab).

  Definition payload_storage_ready :=
    (token ObjectDomain (ptr payload) 40 ∗ type_word (ptr payload) ty ∗
     destructor_slot ty (ap_destroy py) ∗ payload_class py ty flags ∗
     payload_words (ptr payload) (ptr src) (ptr target) (ptr spare))%I.

  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.

  (* This particular nested client performs no tuple allocations.
     Preserve the bucket exactly until tupledealloc can push the block. *)
  Lemma dispatch_payload γ η get set drop code cast inc dealloc t interp b n order :
    have_gc flags = false -> 0 ≤ k < 2000 ->
    payload_entries py get set drop inc -∗
    exception_reads Args get code -∗ args_writes set cast inc (td_xdec e) dealloc -∗
    fntbl_entry drop (impl_Py_DecRef (td_xdec e)) -∗ free_api token ObjectDomain (ap_free py) -∗
    payload_storage_ready -∗ tuple_bucket_cells interp n k head -∗
    payload_destructor γ η tab e push t interp b succ pred n order payload_remainder.
  Proof.
    iIntros (Hgc Hk) "Hentry Hget Hset Hdrop Hfree
      (Hticket & Htype & Hslot & Hclass & Hwords) Hbucket".
    iExists ty, (ap_destroy py). iFrame "Htype Hslot".
    iIntros "Htype Hslot Hdying Hrow (Hthreads & Htail & Htrace & Htuple)".
    iPoseProof (wp_payload_destroy γ η tab py token get set drop code cast inc (td_xdec e)
      dealloc ty flags order Hgc
      with "Hentry Hget Hset Hdrop Hfree Hticket Htype Hclass Hwords Hdying Hrow") as "H".
    iApply (wp_wand with "H"). iIntros (_) "[$ Hclass]".
    iExists k, head. rewrite /payload_remainder. by iFrame.
  Qed.
End Cache.
