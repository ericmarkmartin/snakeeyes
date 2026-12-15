From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Number HashInteger.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Payload LongCode LongHashCode LongValue LongFields LongHelpers
  LongHashFrame LongHashValue LongHashLoop LongHashFinish LongHashSign.

Local Open Scope string_scope.

Section Hash.
  Context `{!refinedcG Σ}.

  Definition long_hash_entries env casts : iProp Σ :=
    (fntbl_entry (lh_compact env) impl__PyLong_IsCompact ∗
     fntbl_entry (lh_count env) impl__PyLong_DigitCount ∗
     fntbl_entry (lh_compact_value env) (match casts with
       | NumericCasts => impl__PyLong_CompactValue | WordViews => impl_snakeeyes_compact_value end) ∗
     fntbl_entry (lh_sign env) (match casts with
       | NumericCasts => impl__PyLong_NonCompactSign | WordViews => impl_snakeeyes_digit_sign end) ∗
     lh_views env casts)%I.

  Lemma wps_hash_compact env casts f p tag d (Φ : val -> iProp Σ) :
    lh_layout f -> long_hash_supported casts tag -> digit_ok d ->
    long_hash_entries env casts -∗ lh_v f ↦ val_of_loc p -∗ lh_x f ↦|it_layout u64| -∗
    long_cells p tag [d] -∗
    (∀ r, ⌜val_to_Z r i64 = Some (reserve_error (digit_sign tag * d))⌝ -∗
      lh_v f ↦|void*| -∗ lh_x f ↦|it_layout u64| -∗ long_cells p tag [d] -∗ Φ r) -∗
    WPs Goto "#13" {{ lh_blocks env casts f, Φ }}.
  Proof.
    iIntros (Hl Hpos Hd) "(_ & _ & #Hvalue & _ & #Hviews) Ha Hx (Htag & Hcell & _) Hnext".
    have Ha := proj1 Hl.
    have Hsupport : signed_word_supported casts (digit_sign tag * d).
    { destruct casts; last done. exact (Z.mul_nonneg_nonneg _ _ Hpos (proj1 Hd)). }
    have Hfit := compact_range tag d Hd.
    iAssert (reads_size (long_tag p tag ∗ digit_cell p 0 d)
      (call_ptr (lh_compact_value env) p) (digit_sign tag * d)) as "#Hread".
    { destruct casts.
      - by iApply (read_numeric_compact_value with "Hvalue").
      - by iApply (read_compact_value with "Hvalue"). }
    iApply (wps_goto _ _ _ (Val (lh_x f) <-{IntOp u64}
      lh_as_word env casts false (Call (Val (lh_compact_value env)) [@{expr} use{PtrOp} (Val (lh_v f))]);
      lh_guard f true)%E); first by destruct casts.
    iNext. wps_bind. iApply (wp_lh_as_word _ _ _ _ _ _ Hsupport Hfit with "Hviews").
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply ("Hread" with "[$Htag $Hcell]"). iIntros (v Hv) "[Htag Hcell]".
    iSplit; first done. iIntros (u Hu).
    iApply (wps_hash_reserve _ _ _ _ _ _ _ Hl Hsupport Hfit Hu with "Hviews Hx").
    iIntros (r Hr) "Hx". iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    by iApply ("Hnext" with "[] Ha Hx [$Htag $Hcell]").
  Qed.

  Lemma wps_hash_multiple env casts f p tag ds (Φ : val -> iProp Σ) :
    lh_layout f -> long_hash_supported casts tag -> digit_count tag = Z.of_nat (length ds) ->
    nonzero_sign (digit_sign tag) -> Forall digit_ok ds ->
    long_hash_entries env casts -∗ lh_v f ↦ val_of_loc p -∗ lh_locals f -∗
    long_cells p tag ds -∗
    (∀ r, ⌜val_to_Z r i64 = Some (reserve_error (residue (magnitude 0 ds) * digit_sign tag))⌝ -∗
      lh_v f ↦|void*| -∗ lh_locals f -∗ long_cells p tag ds -∗ Φ r) -∗
    WPs Goto "#1" {{ lh_blocks env casts f, Φ }}.
  Proof.
    iIntros (Hl Hpos Hlen Hs Hd) "(_ & #Hcount & _ & #Hsign & #Hviews)
      Ha (Hi & Hx & Hs) [Htag Hds] Hnext".
    have Ha := proj1 Hl.
    have Hsupport : signed_word_supported casts (digit_sign tag) by destruct casts.
    iAssert (∀ Ψ : val -> iProp Σ, long_tag p tag -∗
      (∀ v, ⌜val_to_Z v i32 = Some (digit_sign tag)⌝ -∗ long_tag p tag -∗ Ψ v) -∗
      WP call_ptr (lh_sign env) p {{ Ψ }})%I as "Hsigncall".
    { iIntros (Ψ) "Htag HΨ". destruct casts.
      - by iApply (wp_numeric_digit_sign with "Hsign Htag HΨ").
      - by iApply (wp_digit_sign with "Hsign Htag HΨ"). }
    lh_jump casts. wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (read_PyLong_DigitCount with "Hcount") as "#Hsize".
    iApply ("Hsize" with "Htag"). iIntros (iv Hiv) "Htag".
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first exact (val_to_Z_length _ _ _ Hiv).
    iIntros (_) "Hi". wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply ("Hsigncall" with "Htag"). iIntros (sv Hsv) "Htag".
    iApply (wps_store _ _ _ (IntOp i32) with "Hs"); first exact (val_to_Z_length _ _ _ Hsv).
    iIntros (_) "Hs". wps_bind. iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp u64) with "Hx"); first done.
    iIntros (_) "Hx". rewrite Hlen in Hiv.
    iApply (wps_hash_loop _ _ _ _ ds _ _ (i2v 0 u64) 0 _ Hl Hiv eq_refl ltac:(done) Hd
      with "[$Ha $Hi $Hx] Hds").
    iIntros (xv Hxv) "Ha Hi Hx Hds".
    iApply (wps_lh_product _ _ _ _ _ _ _ _ Hl Hsupport Hs (residue_range _) Hsv Hxv
      with "Hviews Hs Hx").
    iIntros (r Hr) "Hs Hx". iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    by iApply ("Hnext" with "[] Ha [$Hi $Hx $Hs] [$Htag $Hds]").
  Qed.

  Theorem wp_long_hash_mode env casts api p tag ds n :
    long_encoding tag ds n -> long_hash_supported casts tag ->
    fntbl_entry api (long_hash_body env casts) -∗ long_hash_entries env casts -∗
    reads_size (long_cells p tag ds) (call_ptr api p) (hash_Z (integer_hash domain64 n)).
  Proof.
    iIntros (Henc Hpos) "#Hfn #Hentries !>". iIntros (Φ) "[Htag Hds] HΦ".
    iPoseProof "Hentries" as "[#Hcompact _]".
    iApply (wp_long_hash_frame with "Hfn"); [by destruct casts|by destruct casts|by destruct casts|].
    iIntros (f Hl) "Ha Hlocals". have Ha := proj1 Hl.
    change (lh_fn_blocks (long_hash_body env casts) f) with (lh_blocks env casts f).
    lh_jump casts. wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (read_PyLong_IsCompact with "Hcompact") as "#Htest".
    iApply ("Htest" with "Htag"). iIntros (v Hv) "Htag".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct Henc as [d Hlt Hd Hsign|ds Hge Hlen Hsign Hd].
    - rewrite (bool_decide_true _ Hlt) (compact_long_hash _ _ Hd Hsign).
      iDestruct "Hlocals" as "(Hi & Hx & Hs)".
      iApply (wps_hash_compact _ _ _ _ _ _ _ Hl Hpos Hd with "Hentries Ha Hx [$Htag $Hds]").
      iIntros (r Hr) "Ha Hx Hcells". iFrame "Ha". iSplitL "Hi Hx Hs"; first by iFrame.
      by iApply ("HΦ" with "[] Hcells").
    - rewrite (bool_decide_false (tag < 16)); last lia. lh_jump casts.
      rewrite (multiple_long_hash _ _ Hd Hsign).
      iApply (wps_hash_multiple _ _ _ _ _ _ _ Hl Hpos Hlen Hsign Hd
        with "Hentries Ha Hlocals [$Htag $Hds]").
      iIntros (r Hr) "Ha Hlocals Hcells". iFrame "Ha Hlocals". by iApply ("HΦ" with "[] Hcells").
  Qed.

  (* The numerical casts and both original sign helpers need a
     nonnegative sign. No word-view helper appears in this instance. *)
  Corollary wp_long_hash_numeric env api p tag ds n :
    long_encoding tag ds n -> 0 <= digit_sign tag ->
    fntbl_entry api (impl_long_hash (lh_compact_value env) (lh_count env)
      (lh_compact env) (lh_sign env)) -∗ long_hash_entries env NumericCasts -∗
    reads_size (long_cells p tag ds) (call_ptr api p) (hash_Z (integer_hash domain64 n)).
  Proof. exact (wp_long_hash_mode env NumericCasts api p tag ds n). Qed.

  (* This is a WP for the named signed specialization. It covers the
     negative sign and the remapping of -1 in both branches. *)
  Corollary wp_snakeeyes_long_hash env api p tag ds n :
    long_encoding tag ds n ->
    fntbl_entry api (impl_snakeeyes_long_hash (lh_compact_value env) (lh_count env)
      (lh_compact env) (lh_sign env) (lh_signed env) (lh_word env)) -∗
    long_hash_entries env WordViews -∗
    reads_size (long_cells p tag ds) (call_ptr api p) (hash_Z (integer_hash domain64 n)).
  Proof. intros Henc. exact (wp_long_hash_mode env WordViews api p tag ds n Henc I). Qed.
End Hash.
