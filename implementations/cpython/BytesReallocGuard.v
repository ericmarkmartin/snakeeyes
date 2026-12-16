From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen UCS4Start
  ObjectDropType TruthOps Probe SequenceCheck FeatureSizes IndexBounds BytesViewGuard
  BytesReallocFrame.
Require SnakeEyes.CPython.ProtocolCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition br_reject flags n := (negb (bytes_flag flags) || bool_decide (n < 0))%bool.

Section Guard.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Definition br_args s pv n :=
    (pointer_word (br_pv s) pv ∗ integer_field (br_length s) i64 n)%I.

  Definition br_starting s pv n :=
    (br_args s pv n ∗ br_v s ↦|void*| ∗ br_old s ↦|it_layout i64| ∗ br_temps s)%I.

  Definition br_control s pv n p :=
    (br_args s pv n ∗ pointer_word (br_v s) p ∗ br_old s ↦|it_layout i64| ∗ br_temps s)%I.

  Definition br_saved s pv n p old :=
    (br_args s pv n ∗ pointer_word (br_v s) p ∗
      integer_field (br_old s) i64 old ∗ br_temps s)%I.

  Lemma br_saved_done s pv n p old Φ r :
    br_saved s pv n p old -∗ Φ r -∗ br_post s Φ r.
  Proof.
    iIntros "([Ha Hb] & Hv & Ho & Ht) Hr". iPoseProof (forget_integer with "Ho") as "Ho".
    by iApply (br_done with "Ha Hb Hv Ho Ht Hr").
  Qed.

  Lemma read_br_guard e s p t flags n P :
    fntbl_entry (br_feature e) ProtocolCode.impl_PyType_HasFeature -∗
    reads_ptr P (call_ptr (br_type e) p) t -∗
    reads_flag (pointer_word (br_v s) p ∗ P ∗ type_flags t flags ∗ integer_field (br_length s) i64 n)
      (LogicalOr (IntOp i32) (IntOp i32) i32
        (lacks_feature (br_feature e) (br_type e) 27 (br_v s)) (negative_index (br_length s)))
      (br_reject flags n).
  Proof.
    iIntros "#Hfeature #Hget".
    iPoseProof (read_drop_type _ (br_v s) with "Hget") as "#Htype".
    iPoseProof (read_feature_bit _ _ _ t flags 27 ltac:(done) ltac:(done) ltac:(done)
      with "Hfeature Htype") as "#Hread".
    iPoseProof (flag_negate with "Hread") as "#Hguard". iApply flag_or.
    - iApply (flag_access with "[] Hguard").
      iIntros "!> (Hv & HP & Hflags & Hn)". iSplitL "Hv HP Hflags"; first by iFrame.
      iIntros "[[Hv HP] Hflags]". by iFrame.
    - iIntros "!>" (Φ) "(Hv & HP & Hflags & %Hb & %iv & %Hi & Hb) Hnext".
      iApply (read_negative_index _ _ _ Hb Hi with "Hb"). iIntros (v Htest) "Hb".
      iApply ("Hnext" with "[] [$Hv $HP $Hflags Hb]"); first done.
      iSplit; first done. iExists iv. by iFrame.
  Qed.

  (* A non-byte argument short-circuits the length comparison. Both errors
     consume the reference and clear the caller's slot before reporting. *)
  Lemma wps_br_guard e s pv n p t flags P Φ :
    fntbl_entry (br_feature e) ProtocolCode.impl_PyType_HasFeature -∗
    reads_ptr P (call_ptr (br_type e) p) t -∗
    br_starting s pv n -∗ pointer_word pv p -∗ P -∗ type_flags t flags -∗
    (br_control s pv n p -∗ pointer_word pv p -∗ P -∗ type_flags t flags -∗
      WPs Goto (if br_reject flags n then "#27" else "#28") {{ br_blocks e s, br_post s Φ }}) -∗
    WPs Goto "#0" {{ br_blocks e s, br_post s Φ }}.
  Proof.
    iIntros "Hfeature Hget ([Ha Hb] & Hv & Ho & Ht) Hp HP Hflags Hnext".
    iPoseProof (read_br_guard e s p t flags n with "Hfeature Hget") as "#Hguard".
    br_jump. wps_bind. wp_bind. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (read_cursor with "Hp"). iIntros "Hp".
    iApply (wps_set_word with "Hv"). iIntros "Hv". wps_bind.
    iApply ("Hguard" with "[$Hv $HP $Hflags $Hb]"). iIntros (v Hv) "(Hv & HP & Hflags & Hb)".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct (br_reject flags n); by iApply ("Hnext" with "[$Ha $Hb $Hv $Ho $Ht] Hp HP Hflags").
  Qed.
End Guard.
