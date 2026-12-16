From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch IntBranch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell ASCIIMask UCS4Widen
  BufferStorage BytesWriterArea Latin1Bytes Latin1Frame Latin1Read Latin1Branch.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Loop.
  Context `{!refinedcG Σ}.

  Lemma wps_latin_guard e w f n i Φ :
    integer_field (lf_index f) i64 i -∗ integer_field (lf_size f) i64 n -∗
    (integer_field (lf_index f) i64 i -∗ integer_field (lf_size f) i64 n -∗
      WPs Goto (if bool_decide (i < n) then "#4" else "#5") {{ latin_blocks e w f, Φ }}) -∗
    WPs Goto "#3" {{ latin_blocks e w f, Φ }}.
  Proof.
    iIntros "Hi Hn Hnext". latin_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hi"). iIntros (v Hv) "Hi".
    iApply wp_right_operand. iApply (wp_read_integer with "Hn"). iIntros (u Hu) "Hn".
    iApply (wp_int_lt _ _ _ _ _ _ Hv Hu). iNext.
    iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (i < n)))); first by apply i2v_bool_Some.
    destruct (bool_decide (i < n)); by iApply ("Hnext" with "Hi Hn").
  Qed.

  Definition latin_state f d n i p :=
    (pointer_word (lf_data f) d ∗ integer_field (lf_size f) i64 n ∗
     integer_field (lf_index f) i64 i ∗ pointer_word (lf_cursor f) p ∗
     lf_char f ↦|it_layout u32| ∗ lf_previous f ↦|void*|)%I.

  (* The unprocessed suffix starts at d+i. The output cursor has
     room for the encoding of that suffix, including two stores for
     every remaining byte >= 128. *)
  Lemma wps_latin_loop e w f d q n data i p room (Φ : val -> iProp Σ) :
    n ≤ max_int i64 -> i + Z.of_nat (length data) = n ->
    (length (latin_utf8 data) ≤ room)%nat ->
    latin_state f d n i p -∗ (d +ₗ i) ↦{q} scan_bytes data -∗ byte_block p room -∗
    (pointer_word (lf_data f) d -∗ integer_field (lf_size f) i64 n -∗ latin_scratch f -∗
      (d +ₗ i) ↦{q} scan_bytes data -∗ writer_filled p room (latin_utf8 data) -∗
      Φ (val_of_loc (latin_after p (latin_utf8 data)))) -∗
    WPs Goto "#3" {{ latin_blocks e w f, Φ }}.
  Proof.
    intros Hmax. revert i p room.
    induction data as [|b data IH]; intros i p room Hsize Hroom;
      iIntros "(Hd & Hn & Hi & Hp & Hk & Hprev) Hsrc Hroom Hnext";
      iApply (wps_latin_guard with "Hi Hn"); iIntros "Hi Hn".
    - rewrite length_nil in Hsize. rewrite (bool_decide_false (i < n)); last lia.
      latin_jump. wps_bind. iApply (read_cursor with "Hp"). iIntros "Hp". iApply wps_return.
      iPoseProof (forget_integer with "Hi") as "Hi". iPoseProof (forget_word with "Hp") as "Hp".
      rewrite /latin_after /= shift_loc_0.
      iApply ("Hnext" with "Hd Hn [$Hi $Hk $Hprev $Hp] Hsrc [Hroom]"). by iApply writer_filled_empty.
    - rewrite length_cons in Hsize. rewrite (bool_decide_true (i < n)); last lia.
      have Hdata : latin_utf8 (b :: data) = (latin_char b ++ latin_utf8 data)%list by done.
      rewrite Hdata length_app in Hroom.
      iEval (rewrite /scan_bytes fmap_cons heap_mapsto_cons shift_loc_assoc) in "Hsrc".
      iDestruct "Hsrc" as "[Hbyte Hsrc]".
      iApply (wps_latin_read _ _ _ _ _ i _ _ ltac:(lia) with "Hd Hi Hk Hbyte").
      iIntros "Hd Hi Hk Hbyte".
      iApply (wps_latin_write _ _ _ _ room b _ ltac:(lia) with "Hp Hprev Hk Hroom").
      iIntros "Hp Hprev Hk Hout Hroom".
      iApply (IH (i + 1) (latin_after p (latin_char b)) (room - length (latin_char b))%nat
        ltac:(lia) ltac:(lia) with "[$Hd $Hn $Hi $Hp $Hk $Hprev] Hsrc Hroom").
      iIntros "Hd Hn Hscratch Hsrc Hfilled".
      rewrite Hdata latin_after_app.
      iApply ("Hnext" with "Hd Hn Hscratch [Hbyte Hsrc] [Hout Hfilled]").
      + rewrite /scan_bytes fmap_cons (heap_mapsto_cons _ _ (scan_bytes data)) shift_loc_assoc. by iFrame.
      + by iApply (prepend_latin _ room b _ ltac:(lia) with "Hout Hfilled").
  Qed.
End Loop.
