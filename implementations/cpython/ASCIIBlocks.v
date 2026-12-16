From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix ASCIIMemory
  ASCIICursors ASCIIFrame ASCIIScalar.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma scan_block_parts {A} (xs : list A) :
  (8 ≤ length xs)%nat ->
  ∃ hd tl, xs = (hd ++ tl)%list ∧ length hd = 8%nat.
Proof.
  intros Hlen. exists (take 8 xs), (drop 8 xs).
  split; first by rewrite take_drop. rewrite length_take. lia.
Qed.

Lemma scan_block_size hd :
  length hd = 8%nat -> scan_size hd = 8.
Proof. by intros H; rewrite /scan_size H. Qed.

Lemma scan_block_end p hd tl :
  length hd = 8%nat ->
  p +ₗ scan_size (hd ++ tl) = (p +ₗ 8) +ₗ scan_size tl.
Proof. intros H. by rewrite scan_size_app (scan_block_size _ H) shift_loc_assoc. Qed.

Section Blocks.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_scan_write_word copy f p q bs old Φ :
    has_layout_loc (sc_aligned f) void* -> has_layout_loc (sc_q f) void* ->
    has_layout_loc (sc_value f) (it_layout u64) ->
    word_aligned q -> length bs = 8%nat -> length old = 8%nat ->
    loc_in_bounds (p +ₗ 8) 0 -∗ q ↦ old -∗
    sc_aligned f ↦ val_of_loc p -∗ sc_q f ↦ val_of_loc q -∗ sc_value f ↦ scan_bytes bs -∗
    (q ↦ scan_bytes bs -∗ sc_aligned f ↦ val_of_loc (p +ₗ 8) -∗
      sc_q f ↦ val_of_loc (q +ₗ 8) -∗ sc_value f ↦|it_layout u64| -∗
      WPs Goto "#20" {{ scan_blocks copy f, Φ }}) -∗
    WPs Goto "#29" {{ scan_blocks copy f, Φ }}.
  Proof.
    iIntros (Ha Hq Hv Hdest Hlen Hold) "#Hsrc Hold Ha Hq Hv Hnext".
    iDestruct (heap_mapsto_loc_in_bounds with "Hold") as "#Hdst".
    iAssert (loc_in_bounds (q +ₗ 8) 0) as "#Hq8".
    { iApply (loc_in_bounds_offset with "Hdst"); first done. all: simpl; unfold addr; lia. }
    have Hval := load_octets bs Hlen.
    scan_jump. wps_bind. iApply (wp_int_local _ _ _ _ _ Hv Hval with "Hv").
    iIntros "Hv". wps_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Hq with "Hq"). iIntros "Hq".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iAssert (q ↦|it_layout u64|)%I with "[Hold]" as "Hout".
    { iExists old. iFrame. iSplit; first done. iPureIntro. by apply word_layout. }
    iApply (wps_store _ _ _ (IntOp u64) with "Hout"); first exact (val_to_Z_length _ _ _ Hval).
    iIntros (_) "Hout". iApply (wps_advance _ _ 8 _ _ _ Ha with "Ha Hsrc"); first done.
    iIntros "Ha". iApply (wps_advance _ _ 8 _ _ _ Hq with "Hq Hq8"); first done.
    iIntros "Hq". iPoseProof (forget_int _ _ _ _ Hv Hval with "Hv") as "Hv".
    by iApply ("Hnext" with "Hout Ha Hq Hv").
  Qed.

  (* Both a failed guard and a word containing a non-ASCII byte finish
     by scanning from the first byte of the current block. *)
  Lemma wps_scan_remainder copy f R p q bs old Φ :
    has_layout_loc (sc_aligned f) void* -> has_layout_loc (sc_q f) void* ->
    has_layout_loc (sc_end f) void* -> length old = length bs ->
    scan_view R p bs -∗ R -∗ q ↦ old -∗
    sc_aligned f ↦ val_of_loc p -∗ sc_q f ↦ val_of_loc q -∗ sc_p f ↦|void*| -∗
    sc_to f ↦|void*| -∗ sc_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
    (⌜has_layout_loc (sc_p f) void*⌝ -∗ R -∗ q ↦ scan_output bs old -∗
      sc_p f ↦ val_of_loc (p +ₗ scanned bs) -∗ sc_aligned f ↦|void*| -∗
      sc_q f ↦|void*| -∗ sc_to f ↦|void*| -∗ sc_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
      WPs Goto "#25" {{ scan_blocks copy f, Φ }}) -∗
    WPs Goto "#22" {{ scan_blocks copy f, Φ }}.
  Proof.
    iIntros (Ha Hq Hz Hlen) "#Hview HR Hold Ha Hq Hp Hto Hz Hnext".
    scan_jump. wps_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hp"); first apply val_of_loc_n_length.
    iIntros (Hp) "Hp". iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wps_scan_scalar _ _ _ _ _ _ _ _ Hp Hq Hz Hlen with "Hview HR Hold Hp Hq Hto Hz").
    iIntros "HR Hout Hp Hq Hto Hz".
    by iApply ("Hnext" with "[] HR Hout Hp Ha Hq Hto Hz").
  Qed.
End Blocks.
