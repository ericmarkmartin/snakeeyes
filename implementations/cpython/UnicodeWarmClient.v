From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReservePool
  ReserveHeap InitReserve ReserveCells SequenceCheck GCHeader MemoryApi UnicodeNewFrame
  UnicodeModifiable UnicodeResizeGuard UnicodeResizeEntry UnicodeResizeValid UnicodeMoveFrame
  UnicodeMoveLoan UnicodeMoveWorker UnicodeMoveClient UnicodeInplaceBindings
  UnicodeWarmFields UnicodeWarmFlush UnicodeWarmReserve.
Require SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Client.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma uw_bind e N tbl :
    uin_free token e (um_runtime e) N tbl -∗ uw_flush token e.
  Proof.
    iIntros "(Hfree & Htable & Hdrop & Hset)". iFrame "Hset".
    by iApply (wp_free_api with "Hfree Htable Hdrop").
  Qed.

  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).

  (* A previously observed compact string can still have a single
     owner. Growing or shortening it may consume that UTF-8 cache
     even when the original object remains at the original address. *)
  Theorem wp_client_resize_warm client api e helper links m pv p new c s k bytes n
      flags v w N obj M mem :
    val_to_Z v i64 = Some (Z.of_nat n) -> 0 < Z.of_nat n ->
    character_count s ≠ Z.of_nat n -> nu_type new = mo_base m ->
    feature flags (1 ≪ 28) = true -> um_runtime e = reserve_runtime d ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_code api (um_resize e) -∗
    um_worker_entries e m -∗ um_bindings token e helper links c N obj -∗
    uin_free token e (um_runtime e) M mem -∗
    pointer_word pv p -∗ uw_text token new p c s k bytes -∗ type_flags (nu_type new) flags -∗
    recovery_entries oom gc d (um_error e) -∗ heap w None -∗
    WP call_index client pv v {{ r, type_flags (nu_type new) flags ∗
      uw_result token oom gc d t interp cls mt pv p new c s k bytes n w r }}.
  Proof.
    iIntros (Hv Hn Hdiff Hty Htext Hrt) "Hclient [Hfn Htype] Hworker Hbind Hfree Hslot
      (%Ht & [Hty Hticket] & Hrecord & Hdata) Hflags Hrecover Hheap".
    iApply (wp_forward_index _ _ _ _ _ _ Hv with "Hclient").
    iApply (wp_PyUnicode_Resize _ _ _ _ _ _ Hv with "Hfn").
    iApply (ur_checked_request _ _ _ _ (type_word p (nu_type new) ∗ type_flags (nu_type new) flags)%I
      (feature flags (1 ≪ 28)) with "[Htype] Hslot [$Hty $Hflags]"); first by iApply um_operand.
    iIntros "Hslot [Hty Hflags]". rewrite Htext bool_decide_eq_false_2; last lia.
    iIntros (z Hz). iPoseProof (um_bind with "Hbind") as "Hsvc".
    iPoseProof (uw_bind with "Hfree") as "Hflush".
    iApply (wp_unicode_resize_warm_reserved token oom gc d t interp cls mt
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hz Hn Hdiff Hty Hrt with
      "Hworker Hsvc Hflush Hslot [$Hty $Hticket $Hrecord $Hdata] Hflags Hrecover Hheap"). done.
  Qed.
End Client.
