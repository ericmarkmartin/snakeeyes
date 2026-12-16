From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells UnicodeUnit UCS4Input.

Local Open Scope Z_scope.

Definition ucs_at (a : loc) width (i : nat) :=
  ((!{PtrOp} (Val a)) at_offset{it_layout (unit_type width), PtrOp, IntOp i32}
    (i2v (Z.of_nat i) i32))%E.

Definition convert_unit it (addr : expr) from :=
  UnOp (CastOp (IntOp it)) (IntOp from) (use{IntOp from} addr)%E.

Definition widen_unit it (addr : expr) width := convert_unit it addr (unit_type width).

Definition ucs_widen := widen_unit u32.

Lemma unit_encoded c it :
  c ∈ it -> val_of_Z c it None = Some (i2v c it).
Proof.
  intros Hfit. destruct (val_of_Z_is_Some None _ _ Hfit) as [v Hv].
  by rewrite /i2v Hv.
Qed.

Lemma unit_widens c width : c ∈ unit_type width -> c ∈ u32.
Proof.
  destruct width; last done.
  - change ((0 ≤ c ≤ 255) -> 0 ≤ c ≤ 4294967295). lia.
  - change ((0 ≤ c ≤ 65535) -> 0 ≤ c ≤ 4294967295). lia.
Qed.

Section Widen.
  Context `{!refinedcG Σ}.

  Lemma read_cursor a p :
    ⊢ reads_ptr (pointer_word a p) (use{PtrOp} (Val a))%E p.
  Proof.
    iIntros "!>" (Φ) "[%Ha Ha] Hnext".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". by iApply ("Hnext" with "[$Ha]").
  Qed.

  Lemma read_ucs_at a p width i :
    Z.of_nat i ∈ i32 -> loc_in_bounds (source_at p width i) 0 -∗
    reads_ptr (pointer_word a p) (ucs_at a width i) (source_at p width i).
  Proof.
    iIntros (Hi) "#Hb !>". iIntros (Φ) "Ha Hnext".
    rewrite /ucs_at. iApply wp_right_operand. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset _ _ p _ _ (Z.of_nat i) with "Hb");
      [apply val_to_of_loc|exact (val_to_of_Z _ _ _ _ (unit_encoded _ _ Hi))|].
    iNext. by iApply "Hnext".
  Qed.

  (* An integer cast propagates the source value's provenance. The
     canonical per-code-unit encoding carries no allocation identifier. *)
  Lemma wp_unit_convert it P addr d q from c (Φ : val -> iProp Σ) :
    has_layout_loc d (it_layout from) -> c ∈ from -> c ∈ it ->
    reads_ptr P addr d -∗ P -∗ d ↦{q} i2v c from -∗
    (P -∗ d ↦{q} i2v c from -∗ Φ (i2v c it)) -∗
    WP convert_unit it addr from {{ Φ }}.
  Proof.
    iIntros (Hd Hfits Htarget) "#Hread HP Hd Hnext".
    have Hbytes := unit_encoded _ _ Hfits. have Hv := val_to_of_Z _ _ _ _ Hbytes.
    rewrite /convert_unit. iApply wp_operand. wp_bind.
    iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_deref with "Hd"); [by right|apply val_to_of_loc|done|exact (i2v_length _ _)|].
    iNext. iIntros (st) "Hd". rewrite (mem_cast_id_int _ _ _ Hv).
    iApply (wp_cast_int _ _ (i2v c it) c); first done.
    { rewrite (val_of_Z_to_prov _ _ _ _ Hbytes). by apply unit_encoded. }
    iNext. by iApply ("Hnext" with "HP Hd").
  Qed.

  Lemma wps_unit_convert it P R src dst d p q from c s Q Φ :
    has_layout_loc d (it_layout from) -> c ∈ from -> c ∈ it ->
    reads_ptr P src d -∗ reads_ptr R dst p -∗ P -∗ R -∗
    d ↦{q} i2v c from -∗ p ↦|it_layout it| -∗
    (P -∗ R -∗ d ↦{q} i2v c from -∗ p ↦ i2v c it -∗ WPs s {{ Q, Φ }}) -∗
    WPs (dst <-{IntOp it} convert_unit it src from; s) {{ Q, Φ }}.
  Proof.
    iIntros (Hd Hfits Htarget) "#Hsrc #Hdst HP HR Hd Hp Hnext". wps_bind.
    iApply (wp_unit_convert it _ _ _ _ _ _ _ Hd Hfits Htarget with "Hsrc HP Hd"). iIntros "HP Hd".
    wps_bind. iApply ("Hdst" with "HR"). iIntros "HR".
    iApply (wps_store _ _ _ (IntOp it) with "Hp"); first exact (i2v_length _ _).
    iIntros (_) "Hp". by iApply ("Hnext" with "HP HR Hd Hp").
  Qed.

  Lemma wp_unit_widen it P addr d q width c (Φ : val -> iProp Σ) :
    has_layout_loc d (it_layout (unit_type width)) -> c ∈ unit_type width -> c ∈ it ->
    reads_ptr P addr d -∗ P -∗ d ↦{q} i2v c (unit_type width) -∗
    (P -∗ d ↦{q} i2v c (unit_type width) -∗ Φ (i2v c it)) -∗
    WP widen_unit it addr width {{ Φ }}.
  Proof. apply wp_unit_convert. Qed.

  Lemma wps_unit_widen it P R src dst d p q width c s Q Φ :
    has_layout_loc d (it_layout (unit_type width)) -> c ∈ unit_type width -> c ∈ it ->
    reads_ptr P src d -∗ reads_ptr R dst p -∗ P -∗ R -∗
    d ↦{q} i2v c (unit_type width) -∗ p ↦|it_layout it| -∗
    (P -∗ R -∗ d ↦{q} i2v c (unit_type width) -∗ p ↦ i2v c it -∗ WPs s {{ Q, Φ }}) -∗
    WPs (dst <-{IntOp it} widen_unit it src width; s) {{ Q, Φ }}.
  Proof. apply wps_unit_convert. Qed.

  Lemma wp_ucs_widen P addr d q width c (Φ : val -> iProp Σ) :
    has_layout_loc d (it_layout (unit_type width)) -> c ∈ unit_type width ->
    reads_ptr P addr d -∗ P -∗ d ↦{q} i2v c (unit_type width) -∗
    (P -∗ d ↦{q} i2v c (unit_type width) -∗ Φ (i2v c u32)) -∗
    WP ucs_widen addr width {{ Φ }}.
  Proof.
    intros Hd Hfits. apply (wp_unit_widen u32); [done|done|by apply (unit_widens _ width)].
  Qed.

  Lemma wps_ucs_widen P R src dst d p q width c s Q Φ :
    has_layout_loc d (it_layout (unit_type width)) -> c ∈ unit_type width ->
    reads_ptr P src d -∗ reads_ptr R dst p -∗ P -∗ R -∗
    d ↦{q} i2v c (unit_type width) -∗ p ↦|it_layout u32| -∗
    (P -∗ R -∗ d ↦{q} i2v c (unit_type width) -∗ p ↦ i2v c u32 -∗ WPs s {{ Q, Φ }}) -∗
    WPs (dst <-{IntOp u32} ucs_widen src width; s) {{ Q, Φ }}.
  Proof.
    intros Hd Hfits. apply (wps_unit_widen u32); [done|done|by apply (unit_widens _ width)].
  Qed.
End Widen.
