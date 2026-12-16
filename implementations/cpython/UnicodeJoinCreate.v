From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells UnicodeAllocation
  UnicodeClass UnicodeMaximum UnicodeJoinFrame UnicodeJoinProbe UnicodeJoinAllocate
  UnicodeJoinMeasure UnicodeJoinMaximum.

Local Open Scope Z_scope.

Section Create.
  Context `{!refinedcG Σ}.
  Implicit Types (n m : nat).

  (* All remaining stack cells except the saved empty singleton and
     the two source pointers, common to Concat and Append. *)
  Definition uj_ready s n m :=
    (uj_result s ↦|void*| ∗ uj_sizes s n m ∗ uj_maxima s)%I.
  Definition uj_writing s r n m :=
    (pointer_word (uj_result s) r ∗ uj_sizes s n m ∗ uj_maxima s)%I.

  Lemma uj_release_ready s n m :
    uj_ready s n m -∗ uj_blank s ↦|void*| -∗ uj_temps s.
  Proof.
    iIntros "(Hr & Hsizes & Hmax) Hblank". iFrame. by iApply uj_discard.
  Qed.

  Lemma uj_release_writing s r n m :
    uj_writing s r n m -∗ uj_blank s ↦|void*| -∗ uj_temps s.
  Proof.
    iIntros "(Hr & Hsizes & Hmax) Hblank".
    iDestruct (forget_word with "Hr") as "Hr". by iApply (uj_release_ready with "[$Hr $Hsizes $Hmax] Hblank").
  Qed.

  Lemma wps_uj_create e s p q n m c d (P R : iProp Σ) (K : loc -> iProp Σ)
      fail success join Q Φ :
    uj_value P (call_ptr (uj_max e) p) u32 (class_limit c) -∗
    uj_value P (call_ptr (uj_max e) q) u32 (class_limit d) -∗
    uj_args s p q -∗ uj_ready s n m -∗ P -∗
    uj_allocate (uj_new e) (Z.of_nat (n + m)) (join_class c d) R K -∗
    ((uj_args s p q -∗ uj_ready s n m -∗ P -∗ R -∗ WPs fail {{ Q, Φ }}) ∧
     (∀ r, ⌜r ≠ NULL_loc⌝ -∗ uj_args s p q -∗ uj_writing s r n m -∗
       P -∗ K r -∗ WPs success {{ Q, Φ }})) -∗
    WPs (Val (uj_a s) <-{IntOp u32} Payload.size_call_expr (uj_max e) (uj_left s);
      Val (uj_b s) <-{IntOp u32} Payload.size_call_expr (uj_max e) (uj_right s);
      Val (uj_a s) <-{IntOp u32} uj_larger (uj_a s) (uj_b s);
      Val (uj_result s) <-{PtrOp} Call (Val (uj_new e))
        [uj_local (uj_total s); (use{IntOp u32} (Val (uj_a s)))%E];
      if{IntOp i32, join}: BinOp (EqOp i32) PtrOp PtrOp
        (use{PtrOp} (Val (uj_result s))) (Val NULL_loc)
      then fail else success) {{ Q, Φ }}.
  Proof.
    iIntros "Hleft Hright Hargs (Hr & (Hmeasured & Htotal) & Hmax) HP Hnew Hnext".
    iApply (wps_uj_max with "Hleft Hright Hargs Hmax HP"). iIntros "Hargs Ha Hb HP".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_read_integer with "Htotal"). iIntros (v Hv) "Htotal".
    iApply (wp_read_integer with "Ha"). iIntros (u Hu) "Ha".
    iDestruct (forget_integer with "Ha") as "Ha".
    iSpecialize ("Hnew" $! v u with "[] []"); [done|done|].
    iApply (wp_wand with "Hnew"). iIntros (out) "Hspace".
    iApply (wps_unicode_space with "Hr Hspace"). iSplit.
    - iDestruct "Hnext" as "[Hfail _]". iIntros "Hr HR".
      by iApply ("Hfail" with "Hargs [$Hr $Hmeasured $Htotal $Ha $Hb] HP HR").
    - iDestruct "Hnext" as "[_ Hsuccess]". iIntros (r [Hnz Hr]) "Hr HK".
      by iApply ("Hsuccess" with "[] Hargs [$Hr $Hmeasured $Htotal $Ha $Hb] HP HK").
  Qed.
End Create.
