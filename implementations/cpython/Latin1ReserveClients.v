From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text WideText.
From SnakeEyes.CAPI Require Import Indexed StringBuffers WideText.
From SnakeEyes.CPython Require Import SequenceCheck Increment GCHeader GCTrackFrame
  NoMemoryGuard ReserveState ReservePool ReserveHeap InitReserve
  UnicodeData UnicodeNewFrame UnicodeAllocator UnicodeNewStorage
  FromWideScanFrame FromWideClients UTF8ViewApi UTF8FillFrame
  BytesNewFrame BytesNewRow BytesTemporary BytesReserve Latin1Size Latin1Clients Latin1Row
  Latin1SizedClients Latin1SizedRoundtrip Latin1Allocators Latin1Reserve.
From SnakeEyes.Examples.StringBuffers Require Import Code.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation recovery := (recovered env c pool t interp cls mt).

  (* The same reporter, clear reserve, tracer and allocator tables
     serve construction, temporary storage and cache allocation. The
     final UTF-8 read uses the just-published cache and returns a loan
     on the same address as the first. *)
  Theorem wp_wide_to_latin_utf8_reserved new h N tbl M mem refs flags fw links l
      ve f wr g d e decode from encode api p v n data slot old w :
    val_to_Z v i64 = Some n -> input_ok (Some (latin_text data)) n ->
    (2 ≤ length data)%nat -> contains_latin data -> feature flags (1 ≪ 28) = true ->
    Z.of_nat (latin_reservation data) ≤ bytes_limit ->
    runtime_global h = reserve_runtime pool -> bn_runtime d = reserve_runtime pool ->
    nu_malloc new = bn_alloc d -> nu_nomemory new = bn_oom d -> fe_nomem f = bn_oom d ->
    fw_regular_entries fw links l decode from (latin_text data) -∗
    new_entries new h (fw_new fw) -∗ new_state new refs flags -∗
    fntbl_entry encode (impl_client_utf8 api) -∗ view_api_entries api ve -∗
    reserved_latin_entries env c pool ve f wr g d e links (CompactData false) -∗
    latin_allocators token f d e N tbl M mem -∗ static_bytes_class d e -∗ heap w None -∗
    source p n (Some (latin_text data)) -∗ size_out slot old None -∗
    WP call_index decode p v {{ v, source p n (Some (latin_text data)) ∗
      (⌜v = val_of_loc NULL_loc⌝ ∗ recovery w ∗ static_bytes_class d e ∗
        new_state new refs flags ∗ size_out slot old None ∨
       ∃ u, ⌜v = val_of_loc u⌝ ∗ new_state new (incremented refs) flags ∗
         latin_receipt token new u (Z.of_nat (length data)) ∗
         latin_sized_followup token u (CompactData false) 1 data
           (temporary_heap d e ∗ recovery w) (temporary_heap d e ∗ heap w None)
           encode slot old) }}.
  Proof.
    iIntros (Hv Hok Hn Hlatin Hflags Hlimit Hrt Hbrt Halloc Hnewerr Hfillerr)
      "Hdecode Hnew Hstate Hencode Hview #Hentries #Htables Hclass Hheap Hsrc Hslot".
    iPoseProof "Hentries" as "(_ & _ & _ & _ & #Hreport)".
    iPoseProof (latin_unicode_malloc _ _ _ _ _ _ _ _ _ Halloc with "Htables") as "#Hmalloc".
    iPoseProof (reserved_new_unicode env c pool t interp cls mt new h w Hrt
      with "[] Hheap") as "Hpaths"; first by rewrite Hnewerr.
    iPoseProof (wp_wide_to_latin_utf8_sized token new h N (bn_runtime d) tbl refs flags
      fw links l ve f wr decode from encode api p v n data slot old
      (recovery w ∗ static_bytes_class d e)%I (heap w None ∗ static_bytes_class d e)%I emp%I
      (temporary_heap d e ∗ recovery w)%I (temporary_heap d e ∗ heap w None)%I
      Hv Hok Hn (latin_allocation_limit _ Hlimit) Hlatin Hflags
      with "Hdecode [$Hnew $Hmalloc] Hstate [Hpaths Hclass] Hencode Hview [] Hsrc Hslot") as "Hrun".
    { iSplit.
      - iDestruct "Hpaths" as "[Hoom _]". iApply (wp_wand with "Hoom").
        iIntros (r) "[$ $]". by iFrame.
      - iDestruct "Hpaths" as "[_ [$ Hresume]]". iIntros "Htrace".
        iFrame "Hclass". by iApply "Hresume". }
    { iIntros "[Hheap Hclass]". iSplitR; first done.
      by iApply (latin_reserve_services token env c pool t interp cls mt ve f wr g d e links
        _ N tbl M mem _ _ Hbrt Hfillerr Hlimit with "Hentries Htables Hclass Hheap"). }
    iApply (wp_wand with "Hrun"). iIntros (r) "[$ [Hfail|Hok]]".
    - iLeft. iDestruct "Hfail" as "($ & [$ $] & $ & $)".
    - iRight. iDestruct "Hok" as (u) "($ & _ & $ & $ & $)".
  Qed.
End Clients.
