From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import Fields IntegerCell ReserveCells UCS4Widen Payload
  UnicodeJoinFrame UnicodeJoinMeasure UnicodeJoinCreate.

Local Open Scope Z_scope.

Definition uj_zero := UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32).
Definition uj_copy_expr e dest offset (src len : loc) :=
  Call (Val (uj_copy e)) [dest; offset; (use{PtrOp} (Val src))%E; uj_zero; uj_local len].
Definition uj_two_calls e s tail :=
  (expr: uj_copy_expr e (use{PtrOp} (Val (uj_result s))) uj_zero (uj_left s) (uj_n s);
   expr: uj_copy_expr e (use{PtrOp} (Val (uj_result s))) (uj_local (uj_n s)) (uj_right s) (uj_m s);
   tail)%E.

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (i n m : nat) (A B R : iProp Σ).

  (* The fast wrapper takes character positions. The source starts
     at zero, while the second destination follows the first string. *)
  Definition uj_copy_at e (r : loc) i (p : loc) n R :=
    (∀ iv nv, ⌜val_to_Z iv i64 = Some (Z.of_nat i)⌝ -∗
       ⌜val_to_Z nv i64 = Some (Z.of_nat n)⌝ -∗
       WP Call (Val (uj_copy e)) [Val r; Val iv; Val p; Val (i2v 0 i64); Val nv] {{ _, R }})%I.

  Definition uj_both e r p q n m R :=
    uj_copy_at e r 0 p n (uj_copy_at e r n q m R).

  Lemma read_uj_zero : ⊢ reads_size emp uj_zero 0.
  Proof.
    iIntros "!>" (Φ) "_ Hnext". iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|].
    iNext. by iApply ("Hnext" with "[] []").
  Qed.

  Lemma wps_uj_copy e dest offset src len r i p n A B R tail Q Φ :
    reads_ptr A dest r -∗ reads_size B offset (Z.of_nat i) -∗
    A -∗ B -∗ pointer_word src p -∗ integer_field len i64 (Z.of_nat n) -∗
    uj_copy_at e r i p n R -∗
    (A -∗ B -∗ pointer_word src p -∗ integer_field len i64 (Z.of_nat n) -∗ R -∗
      WPs tail {{ Q, Φ }}) -∗
    WPs (expr: uj_copy_expr e dest offset src len; tail) {{ Q, Φ }}.
  Proof.
    iIntros "#Hdest #Hoffset HA HB Hsrc Hlen Hcopy Hnext".
    wps_bind. rewrite /uj_copy_expr. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hdest" with "HA"). iIntros "HA".
    iApply ("Hoffset" with "HB"). iIntros (iv Hi) "HB".
    iApply (read_cursor with "Hsrc"). iIntros "Hsrc".
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_read_integer with "Hlen"). iIntros (nv Hn) "Hlen".
    iSpecialize ("Hcopy" $! iv nv with "[] []"); [done|done|].
    iApply (wp_wand with "Hcopy"). iIntros (v) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply ("Hnext" with "HA HB Hsrc Hlen HR").
  Qed.

  Lemma wps_uj_both e s r p q n m R tail Q Φ :
    uj_args s p q -∗ uj_writing s r n m -∗ uj_both e r p q n m R -∗
    (uj_args s p q -∗ uj_writing s r n m -∗ R -∗ WPs tail {{ Q, Φ }}) -∗
    WPs uj_two_calls e s tail {{ Q, Φ }}.
  Proof.
    iIntros "[Ha Hb] (Hr & ((Hn & Hm) & Hk) & Hmax) Hboth Hnext".
    iPoseProof (read_cursor (uj_result s) r) as "#Hresult".
    iPoseProof read_uj_zero as "#Hzero".
    iPoseProof (read_uj_local (uj_n s) n) as "#Hoffset".
    rewrite /uj_two_calls.
    iApply (wps_uj_copy e _ _ _ _ r 0 p n with "Hresult Hzero Hr [] Ha Hn Hboth"); first done.
    iIntros "Hr _ Ha Hn Hsecond".
    iApply (wps_uj_copy with "Hresult Hoffset Hr Hn Hb Hm Hsecond").
    iIntros "Hr Hn Hb Hm HR".
    by iApply ("Hnext" with "[$Ha $Hb] [$Hr $Hn $Hm $Hk $Hmax] HR").
  Qed.
End Copy.
