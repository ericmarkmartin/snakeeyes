From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReservePool
  ReserveHeap InitReserve ReserveCells SequenceCheck UnicodeWriteChecks UnicodeModifiable
  UnicodeResizeGuard UnicodeResizeValid UnicodeMoveFrame UnicodeInplaceFields
  UnicodeInplacePhysical UnicodeInplaceWorker UnicodeInplaceReserve UnicodeInplaceBindings.
Require SnakeEyes.CPython.UnicodeDataCode SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Client.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable env : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc env t interp cls mt).

  (* Conditional on an exact, uniquely owned, uninterned and
     unhashed string whose data buffer is indirect. The theorem
     does not require any constructor to return this layout. *)
  Theorem wp_client_resize_indirect client api e links m pv p v bits width old n d before
      cache flags w N obj M mem :
    val_to_Z v i64 = Some n -> 0 < n -> old ≠ n ->
    feature flags (1 ≪ 28) = true -> interned_bits bits = 0 ->
    uin_layout bits width old before ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_code api (um_resize e) -∗
    uin_worker e m -∗ uin_bindings token e (reserve_runtime env) links d cache N obj M mem -∗
    pointer_word pv p -∗ uin_owner p m flags -∗ uin_header token p bits old d before cache -∗
    recovery_entries oom gc env (um_error e) -∗ heap w None -∗
    WP call_index client pv v {{ r,
      (pointer_word pv p ∗ uin_owner p m flags) ∗
      uin_result token oom gc env t interp cls mt p bits width old n d before cache w r }}.
  Proof.
    iIntros (Hv Hn Hdiff Htext Hi Hlayout)
      "Hclient Hapi Hworker Hbind Hslot (Hlo & Hhi & Hhash & Htype & Hflags)
        (Hlen & [#Hb Hd] & Hstate & Hrest) Hrecover Hheap".
    iApply (wp_client_resize_checked _ _ _ _ _ _ _ _ _ _ Hv with
      "Hclient Hapi Hslot Htype Hflags").
    iIntros "Hslot Htype Hflags". rewrite Htext bool_decide_eq_false_2; last lia.
    iIntros (z Hz).
    iAssert (fntbl_entry (ur_is_compact (um_resize e)) UnicodeDataCode.impl_snakeeyes_unicode_compact)
      as "#Hcompact".
    { iDestruct "Hbind" as "((_ & [(_ & _ & $) _] & _) & _)". }
    iApply (wp_unicode_resize_indirect _ _ _ _ _ _ _ _ _ _ Hz Hn Hdiff Hi (proj1 Hlayout)
      with "Hworker Hcompact Hslot [] Hlen Hstate [$Hlo $Hhi $Hhash $Htype $Hflags]").
    { by iApply (loc_in_bounds_shorten with "Hb"); lia. }
    iIntros "Hslot Hlen Hstate Howner".
    iPoseProof (uin_bind with "Hbind") as "Hsvc".
    iApply (uin_physical _ _ _ _ _ _ _ _ _ _ _ _ Hn Hlayout with
      "Hsvc [$Hlen $Hb $Hd $Hstate $Hrest]").
    by iApply (uin_recover token oom gc env t interp cls mt e p bits width old n d before
      cache w (pointer_word pv p ∗ uin_owner p m flags)%I with "Hrecover Hheap [$Hslot $Howner]").
  Qed.
End Client.
