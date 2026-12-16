From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Memory StringBuffers.
From SnakeEyes.CPython Require Import BufferStorage UnicodeUnit UnicodeClass UnicodeJoinText
  UnicodeInplaceFields UnicodeInplaceWarm UnicodeIndirectBlock UnicodeCacheAddress
  UnicodeSubtypeSource UTF8ViewFields UTF8FillCopy.

Local Open Scope Z_scope.

Definition us_raw c s := uj_units c s ++ i2v 0 (unit_type (class_width c)).
Definition us_initial c := if class_ascii c then UinShared else UinEmpty.

Lemma us_nonempty c s : length (us_raw c s) ≠ 0%nat.
Proof.
  rewrite /us_raw length_app i2v_length /bytes_per_int.
  have := Nat.pow_nonzero 2 (it_byte_size_log (unit_type (class_width c))) ltac:(lia). lia.
Qed.

Section Body.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The full data span owns the terminating code unit even on
     an empty receiver. Resize never has to read this extra unit. *)
  Definition us_tail p c s d cache :=
    (byte_block (p +ₗ 33) 7 ∗ token MemDomain d (length (us_raw c s)) ∗
      (d +ₗ Z.of_nat (length (uj_units c s))) ↦ i2v 0 (unit_type (class_width c)) ∗
      view_cache p (uin_cache_ptr d cache) (uin_cache_size (character_count s) cache) ∗
      uin_side token d cache)%I.

  Definition us_live p c s d cache :=
    ud_indirect_live token p (character_count s) d (us_raw c s) cache (us_state p c).

  Lemma us_join p c s d cache :
    us_view p c d -∗ d ↦ uj_units c s -∗ us_tail p c s d cache -∗
    byte_block (p +ₗ 33) 7 ∗ us_live p c s d cache.
  Proof.
    iIntros "[Hslot Hstate] Hbytes ($ & Hticket & Hzero & Hcache & Hside)".
    rewrite /us_live /ud_indirect_live /uin_view /uin_storage /us_raw heap_mapsto_app.
    by iFrame.
  Qed.

  (* The counted cache covers its own terminator. Its separation
     from the original character block follows from the two spans. *)
  Lemma us_warm_cache c s d k bytes :
    d ↦ us_raw c s ∗ uin_side token d (uin_warm k bytes) ⊣⊢
    d ↦ us_raw c s ∗ cached_block token k bytes.
  Proof.
    rewrite /uin_warm /uin_side. iSplit.
    - iIntros "($ & _ & Hcache)". by rewrite cache_ticket.
    - iIntros "[Hdata Hcache]".
      iAssert (⌜k.2 ≠ d.2⌝)%I as %Hne.
      { by iApply (cache_addresses _ _ _ _ _ (us_nonempty c s) with "Hcache Hdata"). }
      iFrame "Hdata". iSplit; first by rewrite cache_extent.
      by rewrite cache_ticket.
  Qed.
End Body.
