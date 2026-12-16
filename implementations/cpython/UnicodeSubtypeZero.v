From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReserveCells SequenceCheck ObjectRelease LastDispatch
  MemoryTable UnicodeEmpty UnicodeData UnicodeJoinFrame UnicodeResizeGuard UnicodeResizeValid
  UnicodeResizeOwned UnicodeMoveFrame UnicodeSubtypeClient UnicodeSubtypeStatic.
Require SnakeEyes.CPython.UnicodeFromCode SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Zero.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The empty singleton path skips the copy, allocation and
     modifiability checks. It uses precisely the same destructor. *)
  Theorem wp_client_resize_direct_zero client api e r u links pv p typ c s data hash cache
      flags v N obj M mem :
    val_to_Z v i64 = Some 0 -> feature flags (1 ≪ 28) = true -> 0 < character_count s ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_length_code api (um_resize e) -∗
    fntbl_entry (uj_empty (ur_common (um_resize e)))
      (UnicodeFromCode.impl_unicode_get_empty (um_runtime e)) -∗
    loc_in_bounds (um_runtime e) (ly_size UnicodeFromCode.struct_runtime) -∗
    us_entries token (ur_dec (um_resize e)) e r u obj M mem -∗
    fixed_allocator N (um_runtime e) ObjectDomain obj -∗
    data_entries (um_data e) links (IndirectData data) -∗
    release_fields (um_runtime e) r typ -∗ type_flags typ flags -∗
    pointer_word pv p -∗ us_private p typ c s data hash -∗ us_owned token p c s data cache -∗
    WP call_index client pv v {{ z, ⌜z = i2v 0 i32⌝ ∗
      pointer_word pv (empty_unicode (um_runtime e)) ∗ type_flags typ flags ∗
      release_fields (um_runtime e) r typ }}.
  Proof.
    iIntros (Hv Htext Hn)
      "Hclient Hcode Hempty Hrt Hapi Htable Hdata (Htrace & Hd & Hfree) Hflags Hslot
       (Hlo & Hhi & Htype & Hhash & %Hfits & [[#Hb Hptr] Hstate] & Hlen & Hraw) Howned".
    iPoseProof (us_release_api with "Hapi Htable Hdata") as "[Hrelease #Hdirect]".
    iApply (wp_client_resize_zero_owned _ _ _ _ _ _ _ _ _ _ _ Hv Htext Hn with
      "Hclient Hcode Hempty Hrt Hslot Htype Hflags [] Hlen").
    { by iApply (loc_in_bounds_shorten with "Hb"); lia. }
    iIntros "Hslot Htype Hflags Hlen".
    iApply (wp_last_dispatch _ _ _ _ _ None with "Hrelease Htrace Hd Htype Hlo Hhi").
    iIntros "Htrace Hd Htype Hzero".
    iApply (wp_wand with "(Hdirect Hfree [$Hzero $Htype $Hhash $Hb $Hptr $Hstate $Hlen $Hraw]
      Howned)"); first done.
    iIntros (v') "Hfree". by iFrame.
  Qed.
End Zero.
