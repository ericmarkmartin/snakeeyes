From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReservePool
  ReserveHeap InitReserve UnicodeData UTF8ViewFrame UTF8FillFrame UTF8Fill
  BytesNewFrame BytesNewRow BytesTemporary BytesReserve Latin1Size Latin1Clients
  Latin1SizedClients Latin1Allocators.

Local Open Scope Z_scope.

Lemma latin_allocation_limit data :
  Z.of_nat (latin_reservation data) ≤ bytes_limit -> Z.of_nat (length data) ≤ latin_limit.
Proof.
  rewrite latin_reservation_value latin_limit_value.
  change bytes_limit with 9223372036854775774. lia.
Qed.

Section Reserve.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation recovery := (recovered env c pool t interp cls mt).

  Definition reserved_latin_entries ve f wr g d e links path :=
    (fntbl_entry (ve_fill ve) (fill_body f) ∗ fill_accessors f links path ∗
      latin_entries f wr ∗ latin_temporaries f wr g d e ∗
      recovery_entries env c pool (bn_oom d))%I.

  (* On failed writer growth the outer cache allocation is skipped.
     On cache failure the writer has already returned its private
     allocation. Each path can consume the same initially clear pool. *)
  Lemma latin_reserve_services ve f wr g d e links path N tbl M mem data w :
    bn_runtime d = reserve_runtime pool -> fe_nomem f = bn_oom d ->
    Z.of_nat (latin_reservation data) ≤ bytes_limit ->
    reserved_latin_entries ve f wr g d e links path -∗
    latin_allocators token f d e N tbl M mem -∗ static_bytes_class d e -∗ heap w None -∗
    latin_sized_services token ve f wr links path data
      (temporary_heap d e ∗ recovery w) (temporary_heap d e ∗ heap w None).
  Proof.
    iIntros (Hrt Hoom Hlimit) "(Hfill & Haccess & Hlatin & Htemp & #Hreport) Htables Hclass Hheap".
    iDestruct (latin_dispatch with "Htables Htemp") as "[Hentries Hservices]".
    iPoseProof (reserve_temporary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrt Hlimit
      with "Hentries Hreport Hclass Hheap") as "Hwriter".
    iFrame "Hfill Haccess Hservices Hlatin Hwriter". iIntros "[Htemp Hheap]". rewrite Hoom.
    iPoseProof (wp_PyErr_NoMemory_reserve with "Hreport Hheap") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[_ $]". by iFrame.
  Qed.
End Reserve.
