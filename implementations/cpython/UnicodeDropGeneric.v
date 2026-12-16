From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields Probe ReserveCells UCS4Widen ObjectDropType
  ObjectFreeSlot ObjectRelease UnicodeState UnicodeFlags UnicodeWriteChecks UnicodeResizeGuard
  UnicodeMoveFrame UnicodeDropFrame UnicodeDropState UnicodeDropCache UnicodeDropData.
Require SnakeEyes.CPython.UnicodeDataCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Destructor.
  Context `{!refinedcG Σ}.
  Implicit Types (P R S T Q : iProp Σ).

  (* The metadata need not point at live memory after disposal.
     P is read before cache release, R before data release and S
     when the type-specific deallocator receives the object. *)
  Theorem wp_unicode_dealloc_from e r u p t bits (compact separate : bool) P R S T Q :
    flag_bit bits 7 = 0 -> interned_bits bits = 0 -> flag_bit bits 5 = bool_to_Z compact ->
    fntbl_entry (re_slot r) (ud_body e r u) -∗
    fntbl_entry (ur_is_compact (um_resize e)) UnicodeDataCode.impl_snakeeyes_unicode_compact -∗
    state_access p bits P -∗ reads_flag P (call_ptr (um_has e) p) separate -∗
    state_access p bits R -∗ reads_ptr T (call_ptr (re_type r) p) t -∗
    P -∗ T -∗ free_slot t (re_free r) -∗
    (P -∗ if separate then ud_release_cache e p R else R) -∗
    (R -∗ if compact then S else ud_release_data e p S) -∗
    (T -∗ free_slot t (re_free r) -∗ S -∗ WP call_ptr (re_free r) p {{ _, Q }}) -∗
    WP call_ptr (re_slot r) p {{ _, Q }}.
  Proof.
    iIntros (Hstatic Hi Hc) "Hfn Hcompact HPread Htest HRread Hget HP HT Hslot
      Hflush Hrelease Hfree".
    iApply (wp_ud_frame with "Hfn"). iIntros (f) "Ha Hunused".
    iApply (wps_ud_state_from _ _ _ _ _ _ _ _ Hstatic Hi with "HPread Ha HP").
    iIntros "Ha HP".
    iApply (wps_ud_cache_from with "Htest Ha HP Hflush"). iIntros "Ha HR".
    iApply (wps_ud_layout _ _ _ _ _ _ _ _ _ _ Hc with "Hcompact HRread Ha HR Hrelease").
    iIntros "Ha HS". ud_jump.
    iApply (wps_type_free _ _ _ _ _ _ _ Q with
      "Hget [] Ha HT Hslot [Hfree HS] [Hunused]").
    - iApply read_cursor.
    - iIntros "HT Hslot". by iApply ("Hfree" with "HT Hslot HS").
    - iIntros "Ha HQ". by iFrame.
  Qed.
End Destructor.
