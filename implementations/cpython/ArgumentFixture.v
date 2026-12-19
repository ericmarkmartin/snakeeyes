From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Objects ContextActions ContextCases ExceptionFields
  ArgsFinalizer ArgumentSwap ArgumentOrder ArgumentDisposal.
From SnakeEyes.Iris Require Import Ownership RootList RegisteredHeap Collection.
From SnakeEyes.CAPI Require Import Unary Binary Memory HandleTable.
From SnakeEyes.CPython Require Import GCParticipation TuplePushFrame TupleFreeFrame
  TupleReturnCache TupleDropDispatch ExceptionFieldPromote ExceptionArgsWrite
  ExactDisplay ArgumentSnapshots ArgumentExactFields ArgumentLedger ArgumentRelease
  ArgumentPayloadFinalize ArgumentPayloadCache ArgumentPayloadClients.
From SnakeEyes.Examples.ArgumentSwap Require Import Proof.

Local Open Scope Z_scope.

Section Fixture.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable tab : table nat.
  Variable e : tuple_drop.
  Variable push : tuple_push.
  Variable py : payload_env.
  Variable t interp : loc.
  Variable b : Z.
  Variable succ pred ty : loc.
  Variable flags k : Z.
  Variable head : loc.
  Variable twice : bool.
  Local Notation ptr := (address tab).
  Local Notation rest := (payload_remainder e push py succ pred ty flags k head).
  Local Notation initial_storage := (argument_tuple tab e push t interp b succ pred twice).
  Local Notation released_storage := (argument_recycled tab push t interp b twice rest).

  Definition physical_start (token : allocation_domain -> loc -> nat -> iProp Σ) :=
    (count_rows ptr (start_counts twice) ∗ argument_cell tab original ∗ initial_storage ∗
     payload_storage_ready py ty flags token tab ∗
     tuple_bucket_cells interp (argument_length twice) k head)%I.

  Definition physical_exit order v :=
    (⌜v = val_of_loc (ptr (answer order))⌝ ∗ count_rows ptr (answer_counts order) ∗
     argument_cell tab result ∗ released_storage ∗
     ∃ γ η, list_roots γ callers ∗ root γ (answer order) ∗ retired γ old ∗ retired γ payload ∗
       whole γ η removed result (post order) None)%I.

  (* No graph resource or ghost name is required from the caller. The
     count rows enumerate exactly the visible counts on each side. *)
  Theorem wp_argument_fixture token order client get set drop code cast inc dealloc :
    push_base push = ptr 0%nat -> 50 < b -> have_gc flags = false -> 0 ≤ k < 2000 ->
    fntbl_entry client (implementation order get set drop) -∗
    exception_reads Args get code -∗ args_writes set cast inc (td_xdec e) dealloc -∗
    tuple_release_entries e push drop dealloc -∗ payload_entries py get set drop inc -∗
    free_api token ObjectDomain (ap_free py) -∗ physical_start token -∗
    WP call_pair client (ptr src) (ptr target) {{ physical_exit order }}.
  Proof.
    iIntros (Hbase Hb Hgc Hk) "Hclient Hget Hset Hrelease Hentries Hfree
      (Hcounts & Hrow & Htuple & Hpayload & Hbucket)".
    iMod (start_arguments tab twice initial_storage released_storage with "Hcounts Hrow Htuple")
      as (γ η) "(Hr & Ht & Hother & Hw)".
    iPoseProof (wp_argument_swap_payload γ η tab e push py t interp b succ pred ty flags k
      head twice token order client get set drop code cast inc dealloc Hbase Hb Hgc Hk
      with "Hfree Hclient Hget Hset Hrelease Hentries Hpayload Hbucket Hr Ht Hw") as "H".
    iApply (wp_wand with "H").
    iIntros (v) "((_ & Hr & _) & (_ & Ht & _) & [%Hv (_ & Hx & _)] & Hold & Hdead & Hw)".
    iEval (rewrite answer_state) in "Hw".
    iDestruct "Hw" as "(Hw & Hcounts & Hrow & Hstorage)".
    iSplit; first done. iFrame "Hcounts Hrow Hstorage".
    iExists γ,η. iFrame "Hx Hold Hdead Hw".
    rewrite /callers list_roots_cons list_roots_cons. by iFrame.
  Qed.

  Theorem wp_fixture_drop drop xdec dealloc order v :
    fntbl_entry drop (ReleaseCode.impl_Py_DecRef xdec) -∗
    DropContinuation.xdecref_entries xdec dealloc -∗ physical_exit order v -∗
    WP Call (Val drop) [Val v] {{ _, count_rows ptr (end_counts 1 3) ∗
      argument_cell tab result ∗ released_storage ∗
      ∃ γ η, list_roots γ callers ∗ retired γ old ∗ retired γ payload ∗
        whole γ η removed result rs None }}.
  Proof.
    iIntros "Hdrop Hdec (-> & Hcounts & Hrow & Hstorage & %γ & %η &
      Hroots & Hx & Hold & Hdead & Hw)".
    iPoseProof (wp_drop_answer tab γ η drop xdec dealloc order with "Hdrop Hdec Hx Hw Hcounts") as "H".
    iApply (wp_wand with "H"). iIntros (_) "[Hw $]". iFrame "Hrow Hstorage".
    iExists γ,η. by iFrame.
  Qed.
End Fixture.
