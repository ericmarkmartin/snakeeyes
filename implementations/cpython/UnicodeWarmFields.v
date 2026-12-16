From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import StringBuffers.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeUnit UnicodeRecord UnicodePayload
  UnicodeJoinText UnicodeCopyWriter UnicodeMovePack UTF8ViewFields UTF8FillCopy UnicodeCacheAddress.

Local Open Scope Z_scope.

Section Fields.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* A compact non-ASCII object has an inline character array and
     two writable metadata cells for its separate UTF-8 allocation.
     An observer may have populated that allocation before resize. *)
  Definition uw_record p c n k bytes :=
    (initialized_flags p c n ∗ canonical_zero (new_end p c n) (class_width c) ∗
      view_cache p k (Z.of_nat (length bytes)) ∗ cached_block token k bytes)%I.

  Definition uw_text new p c s k bytes :=
    (⌜class_ascii c = false ∧ uj_fits c s⌝ ∗
      unicode_receipt token new p c (character_count s) ∗
      uw_record p c (character_count s) k bytes ∗ new_start p c ↦ uj_units c s)%I.

  Lemma uw_distinct p c s k bytes :
    uw_record p c (character_count s) k bytes -∗ new_start p c ↦ uj_units c s -∗
    ⌜k.2 ≠ (new_start p c).2⌝.
  Proof.
    iIntros "(_ & [_ Hz] & _ & Hcache) Hdata".
    iApply (cache_addresses _ _ _ _ (uj_units c s ++ i2v 0 (unit_type (class_width c)))
      with "Hcache [Hdata Hz]").
    - rewrite length_app i2v_length. rewrite /bytes_per_int.
      have := Nat.pow_nonzero 2 (it_byte_size_log (unit_type (class_width c))) ltac:(lia). lia.
    - rewrite heap_mapsto_app um_last. by iFrame.
  Qed.

  Lemma uw_cold new p c s :
    uj_fits c s -> unicode_receipt token new p c (character_count s) -∗
    initialized_record p c (character_count s) -∗ new_start p c ↦ uj_units c s -∗
    uj_plain token new p c s.
  Proof.
    iIntros (Hfit) "Hreceipt Hrecord Hdata".
    iSplit; first by iPureIntro; split; [apply (uj_valid c)|].
    iFrame. iPureIntro. apply uj_units_size.
  Qed.
End Fields.
