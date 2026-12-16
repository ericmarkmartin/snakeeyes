From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeUnit UCS4Frame UCS4Input
  UCS4Widen UCS4Branch UCS4Mask UCS4Span.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition narrow_begin (byte : bool) := if byte then "#7" else "#18".
Definition narrow_init (byte : bool) := if byte then "#9" else "#20".

Definition ucs_mirror (src dst : loc) (next : stmt) :=
  (Val dst <-{PtrOp} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val src)); next)%E.

Definition ucs_initialize f a width byte :=
  ucs_mirror (uf_target f) (cv_out a) (ucs_mirror (cv_start a) (cv_iter a)
    (Val (cv_end a) <-{PtrOp} UnOp (CastOp PtrOp) PtrOp
       ((use{PtrOp} (Val (cv_start a))) at_offset{it_layout (unit_type width), PtrOp, IntOp i64}
         (use{IntOp i64} (Val (uf_len f))));
     Val (cv_count a) <-{IntOp i64} ucs_distance a width;
     Val (cv_until a) <-{PtrOp} ((use{PtrOp} (Val (cv_iter a)))
       at_offset{it_layout (unit_type width), PtrOp, IntOp u64} (unroll_expr (cv_count a)));
     Goto (narrow_test byte true))%E).

Lemma ucs_begin_lookup e f byte :
  ucs_blocks e f !! narrow_begin byte =
    Some (ucs_mirror (uf_data f) (cv_start (narrow_slots f byte)) (Goto (narrow_init byte))).
Proof. by destruct byte. Qed.

Lemma ucs_init_lookup e f byte :
  ucs_blocks e f !! narrow_init byte =
    Some (ucs_initialize f (narrow_slots f byte) (narrow_width byte) byte).
Proof. by destruct byte. Qed.

Section Initialize.
  Context `{!refinedcG Σ}.

  Lemma wps_set_word a p next Q Φ :
    a ↦|void*| -∗ (pointer_word a p -∗ WPs next {{ Q, Φ }}) -∗
    WPs (Val a <-{PtrOp} Val p; next) {{ Q, Φ }}.
  Proof.
    iIntros "Ha Hnext".
    iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
    iIntros (Ha) "Ha". by iApply ("Hnext" with "[$Ha]").
  Qed.

  Lemma wps_ucs_mirror src dst p next Q Φ :
    pointer_word src p -∗ dst ↦|void*| -∗
    (pointer_word src p -∗ pointer_word dst p -∗ WPs next {{ Q, Φ }}) -∗
    WPs ucs_mirror src dst next {{ Q, Φ }}.
  Proof.
    iIntros "Hs Hd Hnext". rewrite /ucs_mirror. wps_bind. iApply wp_operand.
    iApply (read_cursor with "Hs"). iIntros "Hs". iApply wp_cast_loc; first apply val_to_of_loc.
    iNext. iApply (wps_set_word with "Hd"). by iApply "Hnext".
  Qed.

  Definition ucs_cursors a width p d n :=
    (pointer_word (cv_iter a) d ∗ pointer_word (cv_out a) p ∗
     pointer_word (cv_end a) (source_at d width n) ∗
     pointer_word (cv_until a) (source_at d width (unrolled n)) ∗
     cv_start a ↦|void*| ∗ cv_count a ↦|it_layout i64|)%I.

  Lemma wps_ucs_start e f byte d p s Φ :
    let width := narrow_width byte in let a := narrow_slots f byte in
    pointer_word (uf_data f) d -∗ pointer_word (uf_target f) p -∗
    integer_field (uf_len f) i64 (character_count s) -∗ convert_space a -∗
    ucs_input d width s -∗
    (pointer_word (uf_data f) d -∗ pointer_word (uf_target f) p -∗
      integer_field (uf_len f) i64 (character_count s) -∗ ucs_cursors a width p d (length s) -∗
      ucs_input d width s -∗ WPs Goto (narrow_test byte true) {{ ucs_blocks e f, ucs_post f Φ }}) -∗
    WPs Goto (narrow_begin byte) {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    intros width a.
    iIntros "Hd Hp Hn (Hs & Hi & Ho & He & Hz & Hcount) Hinput Hnext".
    iDestruct (ucs_input_bounds d width s (length s) ltac:(lia) with "Hinput") as "#Hend".
    iDestruct (ucs_input_bounds d width s (unrolled (length s)) (proj1 (unrolled_size _))
      with "Hinput") as "#Huntil".
    iApply (wps_goto _ _ _ _ (ucs_begin_lookup e f byte)). iNext.
    iApply (wps_ucs_mirror with "Hd Hs"). iIntros "Hd Hs".
    iApply (wps_goto _ _ _ _ (ucs_init_lookup e f byte)). iNext. rewrite /ucs_initialize.
    iApply (wps_ucs_mirror with "Hp Ho"). iIntros "Hp Ho".
    iApply (wps_ucs_mirror with "Hs Hi"). iIntros "Hs Hi".
    wps_bind. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply wp_right_operand. iApply (read_cursor with "Hs"). iIntros "Hs".
    iApply (wp_ptr_offset _ _ d _ _ (character_count s) with "Hend"); [apply val_to_of_loc|done|].
    iNext. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_set_word with "He"). iIntros "He". wps_bind.
    iApply (wp_ucs_distance _ _ _ _ _ (val_to_Z_in_range _ _ _ Hv)
      with "Hi He Hinput"). iIntros (x Hx) "Hi He Hinput".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hx with "Hcount"). iIntros "Hcount".
    wps_bind. iApply wp_left_operand.
    iApply (wp_unroll_expr _ (length s) with "Hcount"). iIntros (u Hu) "Hcount".
    iApply wp_right_operand. iApply (read_cursor with "Hi"). iIntros "Hi".
    iApply (wp_ptr_offset _ _ d _ _ (Z.of_nat (unrolled (length s))) with "Huntil");
      [apply val_to_of_loc|done|]. iNext.
    iApply (wps_set_word with "Hz"). iIntros "Hz".
    iDestruct (forget_word with "Hs") as "Hs". iDestruct (forget_integer with "Hcount") as "Hcount".
    by iApply ("Hnext" with "Hd Hp Hn [$Hi $Ho $He $Hz $Hs $Hcount] Hinput").
  Qed.
End Initialize.
