From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ASCIIScanCode ASCIIMask ASCIIPrefix ASCIIMemory
  ASCIIOperands ASCIIFrame ASCIICopy ASCIIUnaligned ASCIIResult MemCopyModel.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Scan.
  Context `{!refinedcG Σ}.

  (* The unaligned path first finds the prefix and then calls memcpy.
     On the aligned path no library entry is needed. *)
  Definition scan_library copy (p : loc) :=
    (if decide (p.2 mod 8 = 0) then True else fntbl_entry copy memcpy_body)%I.

  Theorem wp_ascii_decode_view api copy R p q bs old :
    (word_aligned p -> word_aligned q) ->
    scan_size bs ≤ max_int i64 -> length old = length bs ->
    fntbl_entry api (impl_ascii_decode copy) -∗ scan_library copy p -∗
    scan_view R p bs -∗ scan_guards p bs -∗ R -∗ q ↦ old -∗
    WP Call (Val api) [Val p; Val (p +ₗ scan_size bs); Val q] {{ v,
      ⌜val_to_Z v i64 = Some (scanned bs)⌝ ∗ R ∗ q ↦ scan_output bs old }}.
  Proof.
    iIntros (Hdest Hlen Hold) "#Hfn Hcopy #Hview #Hguard HR Hold".
    iApply (wp_scan_frame with "Hfn"). iIntros (f [Hbase [Hz Hd]]) "Hbase Hz Hd".
    iIntros "(Ha & Hw & Hq & Hv & Hread & Hp & Hto)".
    scan_jump. wps_bind. iApply (wp_ptr_local _ _ _ Hbase with "Hbase"). iIntros "Hbase".
    iApply (wps_store _ _ _ PtrOp with "Hp"); first apply val_of_loc_n_length.
    iIntros (Hp) "Hp". iPoseProof "Hview" as "[#Hvalid _]".
    wps_bind. iApply (wp_scan_alignment _ _ _ _ Hp with "Hp Hvalid HR").
    iIntros "Hp HR". case_bool_decide as Haligned.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      scan_jump. wps_bind. iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
      iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
      iIntros (Ha) "Ha". wps_bind. iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
      iApply (wps_store _ _ _ PtrOp with "Hq"); first apply val_of_loc_n_length.
      iIntros (Hq) "Hq".
      iPoseProof (forget_pointer _ _ Hd with "Hd") as "Hd".
      iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
      iApply (wps_scan_words _ _ _ _ _ _ _ _ Ha Hq Hz Haligned (Hdest Haligned) Hold
        with "Hview Hguard HR Hold Ha Hq Hp Hto Hv Hz").
      iIntros (_) "HR Hout Hp Ha Hq Hto Hv Hz". scan_jump.
      iApply (wps_scan_finish _ _ _ _ _ _ Hp Hbase Hlen with "Hview HR Hp Hbase").
      iIntros (r Hr) "HR Hp Hbase".
      iPoseProof (forget_pointer _ _ Hz with "Hz") as "Hz".
      rewrite /scan_post /scan_locals. by iFrame.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      scan_jump. scan_jump.
      iApply (wps_scan_unaligned _ _ _ _ _ _ Hp Hz with "Hview Hguard HR Hp [$Hw $Hread] Hz").
      iIntros "HR Hp [Hw Hread] Hz".
      iEval (rewrite /scan_library decide_False //) in "Hcopy".
      iApply (wps_scan_memcpy _ _ _ _ _ _ _ _ Hp Hbase Hd Hlen Hold
        with "Hcopy Hview HR Hold Hp Hbase Hd").
      iIntros (r Hr) "HR Hout Hp Hbase Hd".
      iPoseProof (forget_pointer _ _ Hz with "Hz") as "Hz".
      rewrite /scan_post /scan_locals. by iFrame.
  Qed.

  Theorem wp_ascii_decode api copy p q bs old :
    bs ≠ [] -> (word_aligned p -> word_aligned q) ->
    scan_size bs ≤ max_int i64 -> length old = length bs ->
    fntbl_entry api (impl_ascii_decode copy) -∗ scan_library copy p -∗
    scan_guards p bs -∗ p ↦ scan_bytes bs -∗ q ↦ old -∗
    WP Call (Val api) [Val p; Val (p +ₗ scan_size bs); Val q] {{ v,
      ⌜val_to_Z v i64 = Some (scanned bs)⌝ ∗ p ↦ scan_bytes bs ∗ q ↦ scan_output bs old }}.
  Proof.
    iIntros (Hne Hq Hlen Hold) "#Hfn Hcopy #Hguard Hp Hold".
    iPoseProof (scan_view_bytes _ _ Hne) as "#Hview".
    by iApply (wp_ascii_decode_view _ _ _ _ _ _ _ Hq Hlen Hold
      with "Hfn Hcopy Hview Hguard Hp Hold").
  Qed.

  Corollary wp_ascii_decode_full api copy p q bs old :
    bs ≠ [] -> Forall (λ b, byte_val b < 128) bs ->
    (word_aligned p -> word_aligned q) -> scan_size bs ≤ max_int i64 ->
    length old = length bs ->
    fntbl_entry api (impl_ascii_decode copy) -∗ scan_library copy p -∗
    scan_guards p bs -∗ p ↦ scan_bytes bs -∗ q ↦ old -∗
    WP Call (Val api) [Val p; Val (p +ₗ scan_size bs); Val q] {{ v,
      ⌜val_to_Z v i64 = Some (scan_size bs)⌝ ∗ p ↦ scan_bytes bs ∗ q ↦ scan_bytes bs }}.
  Proof.
    iIntros (Hne Hall Hq Hlen Hold) "#Hfn Hcopy #Hguard Hp Hold".
    iPoseProof (wp_ascii_decode _ _ _ _ _ _ Hne Hq Hlen Hold
      with "Hfn Hcopy Hguard Hp Hold") as "Hrun".
    by iEval (rewrite (scan_output_all _ _ Hall Hold) /scanned (scan_prefix_ascii _ Hall)) in "Hrun".
  Qed.
End Scan.
