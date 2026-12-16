From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Payload Probe UnicodeJoinFrame UnicodeJoinGuard
  UnicodeJoinMeasure UnicodeJoinCreate UnicodeAppendFrame UnicodeAppendExtend UnicodeAppendFresh.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ua_local_call (api a : loc) :=
  (Call (Val api) [@{expr} use{PtrOp} (Val a)])%E.
Definition ua_width e s :=
  ((ua_local_call (ua_kind e) (uj_right s)) ≤{IntOp i32, IntOp i32, i32}
   (ua_local_call (ua_kind e) (uj_left s)))%E.
Definition ua_ascii_change e s :=
  ((size_call_expr (ua_ascii e) (uj_left s)) &&{IntOp u32, IntOp u32, i32}
    (UnOp (CastOp (IntOp u32)) (IntOp i32)
       (BinOp (EqOp i32) (IntOp u32) (IntOp u32)
        (UnOp (CastOp (IntOp u32)) (IntOp i32) (Val (i2v 0 i32)))
        (size_call_expr (ua_ascii e) (uj_right s)))))%E.
Definition ua_grow_test e s :=
  ((((ua_local_call (ua_modifiable e) (uj_left s)) &&{IntOp i32, IntOp i32, i32}
      (uj_exact (ua_exact e) (ua_type e) (uj_right s))) &&{IntOp i32, IntOp i32, i32}
     (ua_width e s)) &&{IntOp i32, IntOp i32, i32}
    (BinOp (EqOp i32) (IntOp i32) (IntOp i32) (Val (i2v 0 i32)) (ua_ascii_change e s)))%E.

Section Choice.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (n m : nat) (Φ : val -> iProp Σ).

  Definition ua_can_extend e p q P b :=
    (□ ∀ s, reads_flag (uj_args s p q ∗ P) (ua_grow_test e s) b)%I.

  (* A failed guard runs the fresh-object path. Failed allocation
     or resize goes through the common slot cleanup. *)
  Definition ua_choice e pv p q n m Φ :=
    (∃ P b, ua_can_extend e p q P b ∗ P ∗ (P -∗
      if b then ua_extend e pv q n m Φ else ua_fresh e pv p q n m Φ))%I.

  Lemma wps_ua_choose e s pv p q n m Φ :
    Z.of_nat (n + m) ≤ max_int i64 ->
    ua_side s pv -∗ uj_args (ua_shared s) p q -∗ uj_blank (ua_shared s) ↦|void*| -∗
    uj_result (ua_shared s) ↦|void*| -∗ uj_measured (ua_shared s) n m -∗
    uj_total (ua_shared s) ↦|it_layout i64| -∗ uj_maxima (ua_shared s) -∗
    ua_choice e pv p q n m Φ -∗
    WPs Goto "#5" {{ ua_blocks e s, ua_post s Φ }}.
  Proof.
    iIntros (Hfit) "Hside Hargs Hz Hr Hl Hk Hmax (%P & %b & #Hread & HP & Hbranch)".
    uj_jump. iApply (wps_uj_sum _ _ _ _ _ _ Hfit with "Hl Hk"). iIntros "Hsizes".
    wps_bind. iApply ("Hread" $! (ua_shared s) with "[$Hargs $HP]").
    iIntros (v Hv) "[Hargs HP]". iSpecialize ("Hbranch" with "HP").
    destruct b.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_ua_extend with "Hside Hargs Hz [$Hr $Hsizes $Hmax] Hbranch").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply (wps_ua_allocate with "Hside Hargs Hz [$Hr $Hsizes $Hmax] Hbranch").
  Qed.
End Choice.
