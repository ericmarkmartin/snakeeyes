From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReserveCells SequenceCheck ObjectRelease UnicodeEmpty
  UnicodeNewFrame UnicodeJoinFrame UnicodeResizeGuard UnicodeResizeValid UnicodeResizeOwned
  UnicodeMoveFrame UnicodeWarmFields UnicodeWarmRelease.
Require SnakeEyes.CPython.UnicodeFromCode SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Zero.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The caller publishes the empty singleton before the decrement
     that destroys both buffer allocations of the old string. *)
  Theorem wp_client_resize_warm_zero client api e r u links pv p new c s k bytes
      flags v N obj M mem :
    val_to_Z v i64 = Some 0 -> feature flags (1 ≪ 28) = true -> 0 < character_count s ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_length_code api (um_resize e) -∗
    fntbl_entry (uj_empty (ur_common (um_resize e)))
      (UnicodeFromCode.impl_unicode_get_empty (um_runtime e)) -∗
    loc_in_bounds (um_runtime e) (ly_size UnicodeFromCode.struct_runtime) -∗
    uw_release_entries token (ur_dec (um_resize e)) e r u links c N obj M mem -∗
    release_fields (um_runtime e) r (nu_type new) -∗
    pointer_word pv p -∗ uw_text token new p c s k bytes -∗ type_flags (nu_type new) flags -∗
    WP call_index client pv v {{ z, ⌜z = i2v 0 i32⌝ ∗
      pointer_word pv (empty_unicode (um_runtime e)) ∗ type_flags (nu_type new) flags ∗
      release_fields (um_runtime e) r (nu_type new) }}.
  Proof.
    iIntros (Hv Htext Hn) "Hclient Hcode Hempty Hrt Hentries Hrelease Hslot
      (%Ht & [Hty Hticket] & ((Hlen & Hflags) & Hz & [#Hb Hview] & Hcache) & Hdata) Htype".
    iApply (wp_client_resize_zero_owned _ _ _ _ _ _ _ _ _ _ _ Hv Htext Hn with
      "Hclient Hcode Hempty Hrt Hslot Hty Htype [] Hlen").
    { by iApply (loc_in_bounds_shorten with "Hb"); lia. }
    iIntros "Hslot Hty Htype Hlen".
    iPoseProof (wp_uw_release token _ _ _ _ _ p new c s k bytes _ _ _ _ with
      "Hentries Hrelease [$Hty $Hticket $Hlen $Hflags $Hz $Hb $Hview $Hcache $Hdata]")
      as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (w) "Hrelease". by iFrame.
  Qed.
End Zero.
