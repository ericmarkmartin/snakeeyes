From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import ReserveCells Release SharedCount ClearSlot UnicodeJoinFrame
  UnicodeAppendClear UnicodeAppendArguments UnicodeAppendStore UnicodeAppendFresh.

Local Open Scope Z_scope.

Section Finish.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  (* A caller may thread the slot into a last-owner destructor. On
     failure the destructor gets NULL. On success it can inspect the
     original slot and must return enough space for the final store. *)
  Lemma ua_clear_release e dealloc pv p R :
    decrement_code (ua_dec e) dealloc -∗ loc_in_bounds p 0 -∗ pointer_word pv p -∗
    (pointer_word pv NULL_loc -∗ can_release dealloc p R) -∗ ua_cleanup e pv (λ _, R).
  Proof.
    iIntros "(%check & Hdec & Htest) #Hp Hslot Hdrop". iExists p. iFrame "Hslot".
    iDestruct (loc_in_bounds_has_alloc_id with "Hp") as %[z Hz].
    rewrite /ua_error /clear_slot bool_decide_false; last by intros ->.
    iFrame "Hp". iIntros "Hslot". by iApply (release_nonnull with "Hdec Htest (Hdrop Hslot)").
  Qed.

  Lemma ua_store_release e dealloc pv p r R :
    decrement_code (ua_dec e) dealloc -∗ pointer_word pv p -∗
    (pointer_word pv p -∗ can_release dealloc p (ua_place pv r R)) -∗ ua_replace e pv p r R.
  Proof.
    iIntros "(%check & Hdec & Htest) Hslot Hdrop".
    by iApply (release_nonnull with "Hdec Htest (Hdrop Hslot)").
  Qed.

  Lemma ua_clear_shared e dealloc pv p n R :
    1 < n -> decrement_code (ua_dec e) dealloc -∗ pointer_word pv p -∗ count_words p n -∗
    (pointer_word pv NULL_loc -∗ count_words p (shared_step n) -∗ R) -∗ ua_cleanup e pv (λ _, R).
  Proof.
    iIntros (Hn) "#Hdec Hslot Hcount Hnext".
    iAssert (loc_in_bounds p 0) as "#Hp".
    { iDestruct "Hcount" as "[[#Hb _] _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iApply (ua_clear_release with "Hdec Hp Hslot"). iIntros "Hslot".
    iApply (can_release_mono with "[Hcount] (Hnext Hslot)").
    by iApply (can_release_shared with "Hcount").
  Qed.

  Lemma ua_store_shared e dealloc pv p r n R :
    1 < n -> decrement_code (ua_dec e) dealloc -∗ pointer_word pv p -∗ count_words p n -∗
    (pointer_word pv r -∗ count_words p (shared_step n) -∗ R) -∗ ua_replace e pv p r R.
  Proof.
    iIntros (Hn) "Hdec Hslot Hcount Hnext".
    iApply (ua_store_release with "Hdec Hslot"). iIntros "Hslot".
    iApply (can_release_mono _ _ (count_words p (shared_step n)) with "[Hcount]").
    { by iApply (can_release_shared with "Hcount"). }
    iIntros "Hcount". iApply (ua_place_from with "Hslot").
    iIntros "Hslot". by iApply ("Hnext" with "Hslot Hcount").
  Qed.
End Finish.
