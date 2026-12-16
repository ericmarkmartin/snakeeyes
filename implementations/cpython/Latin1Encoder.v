From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch Indexed.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeUnit ASCIIMask
  UnicodeAllocation UCS4Widen UTF8FillFrame UTF8FillEncode BytesWriterRow BytesWriter
  Latin1Bytes Latin1Frame Latin1Size Latin1Loop Latin1Buffer.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Encoder.
  Context `{!refinedcG Σ}.
  Implicit Types (P : val -> iProp Σ).

  Definition latin_post_data f d q data P :=
    latin_post f (λ v, d ↦{q} scan_bytes data ∗ P v)%I.

  Lemma wps_latin_start e w f d q data v P :
    Z.of_nat (length data) ≤ latin_limit ->
    lf_writer f ↦|void*| -∗ pointer_word (lf_data f) d -∗
    integer_field (lf_size f) i64 (Z.of_nat (length data)) -∗
    lf_max f ↦|it_layout i64| -∗ latin_scratch f -∗
    d ↦{q} scan_bytes data -∗ latin_space data P v -∗
    WPs (Val (lf_cursor f) <-{PtrOp} Val v;
      if{IntOp i32, Some "#2"}: BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val (lf_cursor f))) (Val NULL_loc)
      then Goto "#9" else Goto "#10") {{ latin_blocks e w f, latin_post_data f d q data P }}.
  Proof.
    iIntros (Hlimit) "Hwr Hd Hn Hmax (Hi & Hk & Hprev & Hcursor) Hsrc Hspace".
    iApply (wps_unicode_space with "Hcursor Hspace"). iSplit.
    - iIntros "Hcursor Hnull". latin_jump. iApply wps_return.
      iPoseProof (forget_word with "Hd") as "Hd". iPoseProof (forget_integer with "Hn") as "Hn".
      rewrite /latin_post_data /latin_post /latin_scratch. by iFrame.
    - iIntros (p [_ Hp]) "Hcursor [Hroom Hclose]". latin_jump. latin_jump.
      iApply (wps_set_cast _ _ _ 0 with "Hi"); [done|done|]. iIntros "Hi".
      have Hmax : Z.of_nat (length data) ≤ max_int i64.
      { rewrite latin_limit_value in Hlimit. change (Z.of_nat (length data) ≤ 9223372036854775807). lia. }
      iApply (wps_latin_loop _ _ _ d q _ data 0 p _ _ Hmax ltac:(lia) (latin_length data)
        with "[Hd Hn Hi Hcursor Hk Hprev] [Hsrc] Hroom").
      + rewrite /latin_state /pointer_word. by iFrame.
      + by rewrite shift_loc_0.
      + iIntros "Hd Hn Hscratch Hsrc Hfilled". rewrite shift_loc_0.
        iPoseProof (forget_word with "Hd") as "Hd". iPoseProof (forget_integer with "Hn") as "Hn".
        rewrite /latin_post_data /latin_post. iFrame. by iApply "Hclose".
  Qed.

  (* _Alloc receives the actual product size*2. If it returns a
     non-null pointer, both the writer and its output appear in P
     only after the last store. *)
  Theorem wp_ucs1lib_utf8_encoder e w wr h d nv q data P :
    val_to_Z nv i64 = Some (Z.of_nat (length data)) ->
    Z.of_nat (length data) ≤ latin_limit ->
    fntbl_entry (fe_encode1 e) (latin_body e w) -∗ writer_entries e w -∗
    d ↦{q} scan_bytes data -∗ writer_slot wr -∗ latin_request w wr data P -∗
    WP encode_to e ByteWidth wr h d nv {{ v, d ↦{q} scan_bytes data ∗ P v }}.
  Proof.
    iIntros (Hv Hlimit) "Hfn #Hentries Hsrc Hslot Halloc".
    iApply (wp_latin_frame _ _ _ _ _ _ _ _ Hv with "Hfn").
    iIntros (f) "Hwr Hd Hn Hmax Hscratch". iApply (wps_latin_limit with "Hn Hmax").
    iIntros "Hn Hmax". rewrite (bool_decide_false (Z.of_nat (length data) > latin_limit)); last lia.
    latin_jump. latin_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Hwr"). iIntros "Hwr".
    iPoseProof (wp_writer_initial with "Hentries Hslot") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hinit".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Hwr"). iIntros "Hwr".
    iApply (wp_latin_reservation _ data _ Hlimit with "Hn Hmax"). iIntros (u Hu) "Hn Hmax".
    iApply (wp_wand with "(Halloc [//] Hinit)"). iIntros (v) "Hspace".
    iPoseProof (forget_word with "Hwr") as "Hwr".
    by iApply (wps_latin_start _ _ _ _ _ _ _ _ Hlimit with "Hwr Hd Hn Hmax Hscratch Hsrc Hspace").
  Qed.

  Theorem wp_ucs1lib_utf8_small e w wr h d nv q data :
    val_to_Z nv i64 = Some (Z.of_nat (length data)) -> (length data ≤ 256)%nat ->
    fntbl_entry (fe_encode1 e) (latin_body e w) -∗ writer_entries e w -∗
    d ↦{q} scan_bytes data -∗ writer_slot wr -∗
    WP encode_to e ByteWidth wr h d nv {{ v,
      d ↦{q} scan_bytes data ∗ latin_complete e wr data v }}.
  Proof.
    iIntros (Hv Hn) "Hfn #Hentries Hsrc Hslot".
    iApply (wp_ucs1lib_utf8_encoder _ _ _ _ _ _ _ _ _ Hv with "Hfn Hentries Hsrc Hslot").
    - rewrite latin_limit_value. lia.
    - by iApply (latin_small_request with "Hentries").
  Qed.
End Encoder.
