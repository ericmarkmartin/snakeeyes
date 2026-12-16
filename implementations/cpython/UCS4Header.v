From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Ssize.
From SnakeEyes.CPython Require Import UCS4Frame UCS4Entry IntegerCell ReserveCells CFunctionClass
  UnicodeCharCode UnicodeState UnicodeData UnicodeUnit UnicodeReadHit CharKind ContainerCode Payload.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ucs_need n flag := if bool_decide (flag ≠ 0) then n + 1 else n.

Section Header.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ucs_entries e links path :=
    (fntbl_entry (uc_kind e) impl_snakeeyes_unicode_kind ∗
     data_entries (uc_data e) links path ∗
     fntbl_entry (uc_length e) impl_PyUnicode_GET_LENGTH)%I.

  Definition ucs_header h path width n :=
    (char_location h path width ∗ unicode_length h n)%I.

  Definition ucs_counts f cap need :=
    (uf_string f ↦|void*| ∗ integer_field (uf_cap f) i64 cap ∗
     integer_field (uf_need f) i64 need)%I.

  Definition ucs_data f dst src width n flag :=
    (pointer_word (uf_target f) dst ∗ pointer_word (uf_data f) src ∗
     integer_field (uf_kind f) i32 (unit_kind width) ∗
     integer_field (uf_len f) i64 n ∗ integer_field (uf_flag f) i32 flag)%I.

  Lemma wps_ucs_need e f n flag Φ :
    (flag ≠ 0 -> n < max_int i64) ->
    integer_field (uf_flag f) i32 flag -∗ integer_field (uf_need f) i64 n -∗
    (integer_field (uf_flag f) i32 flag -∗ integer_field (uf_need f) i64 (ucs_need n flag) -∗
      WPs Goto "#1" {{ ucs_blocks e f, ucs_post f Φ }}) -∗
    WPs (if{IntOp i32, Some "#1"}: use{IntOp i32} (Val (uf_flag f))
      then Goto "#40" else Goto "#41") {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros (Hbound) "Hflag Hn Hnext". wps_bind.
    iApply (wp_read_integer with "Hflag"). iIntros (v Hv) "Hflag".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). rewrite /ucs_need.
    case_bool_decide as Hflag.
    - ucs_jump. iDestruct "Hn" as "(%Ha & %iv & %Hi & Hn)".
      iApply (wps_increment _ _ _ _ _ (max_int i64) _ Ha Hi (Hbound Hflag) with "Hn"); first done.
      iIntros (u Hu) "Hn". iApply ("Hnext" with "Hflag [Hn]").
      iSplit; first done. iExists u. by iFrame.
    - ucs_jump. by iApply ("Hnext" with "Hflag Hn").
  Qed.

  (* The UCS-4 extractor and UTF-8 cache writer read these three
     values in order. The shared statement keeps each stack cell
     separate from the object metadata being borrowed. *)
  Lemma wps_unicode_inputs h path width n links kind data get_length a kslot dslot nslot s Q Φ :
    fntbl_entry kind impl_snakeeyes_unicode_kind -∗ data_entries data links path -∗
    fntbl_entry get_length impl_PyUnicode_GET_LENGTH -∗ ucs_header h path width n -∗
    pointer_word a h -∗ kslot ↦|it_layout i32| -∗ dslot ↦|void*| -∗ nslot ↦|it_layout i64| -∗
    (ucs_header h path width n -∗ pointer_word a h -∗
      integer_field kslot i32 (unit_kind width) -∗ pointer_word dslot (data_pointer h path) -∗
      integer_field nslot i64 n -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val kslot <-{IntOp i32} Call (Val kind) [use{PtrOp} (Val a)] ;
      Val dslot <-{PtrOp} Call (Val data) [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))] ;
      Val nslot <-{IntOp i64} Call (Val get_length) [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))] ;
      s) {{ Q, Φ }}.
  Proof.
    iIntros "Hkind Hdata Hlength [Hloc Hlengthcell] [%Ha Ha] Hk Hd Hn Hnext".
    iDestruct "Hloc" as (bits Hwidth) "[Hstate Hfields]".
    wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_kind_state with "Hkind Hstate") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (k) "[%Hk Hstate]".
    rewrite Hwidth in Hk. iApply (wps_set_integer _ _ _ _ _ _ _ Hk with "Hk"). iIntros "Hk".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iPoseProof (wp_PyUnicode_DATA with "Hdata Hstate Hfields") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (d) "(%Heq & Hstate & Hfields)". subst d.
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iPoseProof (read_PyUnicode_GET_LENGTH with "Hlength") as "#Hread".
    iApply ("Hread" with "Hlengthcell"). iIntros (u Hu) "Hlengthcell".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hu with "Hn"). iIntros "Hn".
    iApply ("Hnext" with "[$Hlengthcell Hstate Hfields] [$Ha] Hk [$Hd] Hn").
    - iExists bits. by iFrame.
    - done.
    - done.
  Qed.

  (* The choice of destination is made after reading the source header
     and computing the length, including the optional trailing zero. *)
  Lemma wps_ucs_destination e f p Φ :
    wp_if_precond p -∗ pointer_word (uf_target f) p -∗
    (pointer_word (uf_target f) p -∗
      WPs Goto (if bool_decide (p = NULL_loc) then "#31" else "#34")
        {{ ucs_blocks e f, ucs_post f Φ }}) -∗
    WPs Goto "#1" {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros "Hpre [%Hb Hb] Hnext". ucs_jump. wps_bind. iApply wp_left_operand.
    iApply wp_cast_int_null; first done. iNext. iApply wp_right_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_null_left with "Hpre").
    iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (p = NULL_loc))));
      first by rewrite i2v_bool_Some.
    destruct (bool_decide (p = NULL_loc)); by iApply ("Hnext" with "[$Hb]").
  Qed.

  Theorem wp_ucs_header e links api h p cv fv cap flag path width n Φ :
    val_to_Z cv i64 = Some cap -> val_to_Z fv i32 = Some flag ->
    (flag ≠ 0 -> n < max_int i64) ->
    fntbl_entry api (ucs_body e) -∗ ucs_entries e links path -∗ wp_if_precond p -∗
    ucs_header h path width n -∗
    (∀ f, ucs_header h path width n -∗ ucs_counts f cap (ucs_need n flag) -∗
      ucs_data f p (data_pointer h path) width n flag -∗ worker_space f -∗
      WPs Goto (if bool_decide (p = NULL_loc) then "#31" else "#34")
        {{ ucs_blocks e f, ucs_post f Φ }}) -∗
    WP transfer api h p cv fv {{ Φ }}.
  Proof.
    iIntros (Hcv Hfv Hbound) "Hfn (Hkind & Hdata & Hlength) Htest Hheader Hnext".
    iApply (wp_ucs_frame _ _ _ _ _ _ _ _ _ Hcv Hfv with "Hfn").
    iIntros (f) "(Ha & Hb & Hcap & Hflag) (Hk & Hd & Hn & Hm) Hworker".
    ucs_jump.
    iApply (wps_unicode_inputs with "Hkind Hdata Hlength Hheader Ha Hk Hd Hn").
    iIntros "Hheader Ha Hk Hd Hn". wps_bind.
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hm"). iIntros "Hm".
    iApply (wps_ucs_need _ _ _ _ _ Hbound with "Hflag Hm"). iIntros "Hflag Hm".
    iApply (wps_ucs_destination with "Htest Hb"). iIntros "Hb".
    iDestruct (forget_word with "Ha") as "Ha".
    by iApply ("Hnext" with "Hheader [$Ha $Hcap $Hm] [$Hb $Hd $Hk $Hn $Hflag] Hworker").
  Qed.
End Header.
