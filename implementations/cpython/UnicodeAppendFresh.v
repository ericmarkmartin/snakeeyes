From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import ReserveCells ReferenceTemps UCS4Widen
  UnicodeJoinFrame UnicodeJoinMeasure UnicodeJoinCreate UnicodeJoinCopy UnicodeJoinRequest
  UnicodeAppendFrame UnicodeAppendClear UnicodeAppendArguments UnicodeAppendStore.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.
  Implicit Types (n m : nat) (R : iProp Σ) (Φ : val -> iProp Σ).

  (* The proof of the release may need the slot. On success CPython
     stores only after Py_DECREF. On error it clears before Py_DECREF. *)
  Definition ua_replace e pv p r R :=
    (WP call_ptr (ua_dec e) p {{ _, ua_place pv r R }})%I.

  Definition ua_fresh e pv p q n m Φ :=
    uj_fresh (ua_common e) p q n m (ua_cleanup e pv Φ) (λ r, ua_replace e pv p r (Φ VOID)).

  Lemma wps_ua_copy e s pv p q r n m Φ :
    ua_side s pv -∗ uj_args (ua_shared s) p q -∗ uj_blank (ua_shared s) ↦|void*| -∗
    uj_writing (ua_shared s) r n m -∗
    uj_both (ua_common e) r p q n m (ua_replace e pv p r (Φ VOID)) -∗
    WPs Goto "#17" {{ ua_blocks e s, ua_post s Φ }}.
  Proof.
    iIntros "[Hslot Htemps] Hargs Hz Hready Hboth". uj_jump.
    iApply (wps_uj_both with "Hargs Hready Hboth").
    iIntros "[[%Ha Ha] Hb] (Hr & Hsizes & Hlimits) Hdrop".
    iApply (wps_release_local _ _ _ _ _ _ _ Ha with "Ha Hdrop"). iIntros "Ha Hplace".
    wps_bind. iApply (read_cursor with "Hr"). iIntros "Hr".
    iApply (wps_ua_place with "Hslot Hplace"). iIntros "Hslot Hout".
    iApply (wps_ua_return with "[$Hslot $Htemps] [-Hout] Hout").
    iDestruct (forget_word with "Hb") as "Hb". iFrame "Ha Hb".
    by iApply (uj_release_writing with "[$Hr $Hsizes $Hlimits] Hz").
  Qed.

  Lemma wps_ua_allocate e s pv p q n m Φ :
    ua_side s pv -∗ uj_args (ua_shared s) p q -∗ uj_blank (ua_shared s) ↦|void*| -∗
    uj_ready (ua_shared s) n m -∗ ua_fresh e pv p q n m Φ -∗
    WPs Goto "#16" {{ ua_blocks e s, ua_post s Φ }}.
  Proof.
    iIntros "Hside Hargs Hz Hready (%P & %c & %d & %R & %K & Hleft & Hright & HP & Hmake & Hnext)".
    uj_jump. iApply (wps_uj_create with "Hleft Hright Hargs Hready HP Hmake"). iSplit.
    - iDestruct "Hnext" as "[Hfail _]". iIntros "Hargs Hready HP HR". uj_jump.
      iDestruct ("Hfail" with "HP HR") as (old) "[Hslot Hclear]".
      iApply (wps_ua_error with "Hside [-Hslot Hclear] Hslot Hclear").
      iApply (uj_close with "Hargs"). by iApply (uj_release_ready with "Hready Hz").
    - iDestruct "Hnext" as "[_ Hsuccess]". iIntros (r Hnz) "Hargs Hready HP HK". uj_jump.
      iApply (wps_ua_copy with "Hside Hargs Hz Hready"). by iApply ("Hsuccess" with "[] HP HK").
  Qed.
End Allocate.
