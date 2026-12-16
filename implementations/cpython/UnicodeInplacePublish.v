From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import CharKind IntegerCell ReserveCells UnicodeState UnicodeUnit
  UTF8ViewFields UnicodeMoveFrame UnicodeCacheSet UnicodeInplaceSlot UnicodeInplaceMath
  UnicodeInplaceCommit UnicodeInplaceFinish UnicodeInplaceFields UnicodeInplaceImage UnicodeInplaceZero.
Require SnakeEyes.CPython.UnicodeWriteCode SnakeEyes.CPython.UnicodeCharCode.

Local Open Scope Z_scope.

Section Publish.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R : iProp Σ).

  Definition uin_rebase e cache :=
    if uin_shared cache then um_setters e else emp%I.

  Definition uin_view p d n cache :=
    view_cache p (uin_cache_ptr d (uin_clean cache)) (uin_cache_size n (uin_clean cache)).

  Lemma uin_update e p old n d r cache R :
    uin_rebase e cache -∗ uin_slot p d -∗ uin_view p d old cache -∗
    (uin_slot p r -∗ uin_view p r n cache -∗ R) -∗
    uin_commit e p n (uin_shared cache) r R.
  Proof.
    iIntros "Hset [#Hb Hd] Hview Hnext". iDestruct (forget_word with "Hd") as "Hd".
    iFrame "Hb Hd". iIntros "Hslot". iSpecialize ("Hnext" with "Hslot").
    destruct cache; try by iApply "Hnext".
    by iApply (um_set_cache with "Hset Hview Hnext").
  Qed.

  Definition uin_writes e cache :=
    (uin_rebase e cache ∗
     fntbl_entry (um_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind ∗
     fntbl_entry (um_write e) UnicodeWriteCode.impl_PyUnicode_WRITE)%I.

  Lemma uin_publish e p bits width old n d before r raw cache R :
    0 < n -> kind_bits bits = unit_kind width ->
    resized (max_int i64) (Some before) (uin_sizeof width n) raw ->
    uin_writes e cache -∗ integer_field (p +ₗ 16) i64 old -∗
    uin_slot p d -∗ state_byte p bits -∗ uin_view p d old cache -∗
    uin_buffer token r raw -∗
    (∀ out, ⌜uin_image width n before out⌝ -∗
      uin_header token p bits n r out (uin_clean cache) -∗ R) -∗
    uin_commit e p n (uin_shared cache) r (uin_length e p r n R).
  Proof.
    iIntros (Hn Hkind Hresize) "(Hset & Hkind & Hwrite) Hlen Hslot Hstate Hview Hdata Hnext".
    iApply (uin_update with "Hset Hslot Hview"). iIntros "[#Hb Hr] Hview".
    iDestruct (forget_integer with "Hlen") as "Hlen".
    iSplitR; first by iApply (loc_in_bounds_shorten with "Hb"); lia.
    iFrame "Hlen". iIntros "Hlen".
    iApply (uin_write_zero _ _ _ _ _ _ _ _ _ _ Hn Hkind Hresize with
      "Hkind Hwrite Hstate Hdata"). iIntros (out Himage) "Hstate Hdata".
    iApply ("Hnext" with "[]"); first done.
    rewrite /uin_header /uin_row /uin_slot /uin_fields /uin_view.
    iFrame "Hb Hlen Hr Hstate Hview Hdata". by destruct cache.
  Qed.
End Publish.
