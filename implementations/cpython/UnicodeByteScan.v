From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack TwoArgs.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix ASCIIMemory ASCIICursors
  UnicodeUnitsCode UnicodeByteGuard UnicodeByteFrame UnicodeByteStep UnicodeByteScalar.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Scan.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Lemma wps_ub_loop f q R p bs :
    has_layout_loc (ub_cursor f) void* -> has_layout_loc (ub_end f) void* ->
    scan_view_at q R p bs -∗ ub_ready p bs -∗ R -∗
    ub_cursor f ↦ val_of_loc p -∗ ub_temps f -∗ ub_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
    WPs Goto "#1" {{ ub_blocks f, ub_post f R bs }}.
  Proof.
    intros Hp Hz. revert p.
    induction bs as [bs IH] using (well_founded_induction (well_founded_ltof _ (@length byte))).
    intros p. iIntros "#Hview #Hready HR Hp Htemps Hz".
    indexed_jump. wps_bind.
    iApply (wp_scan_compare_at _ _ _ _ _ _ false _ Hp Hz with "Hp Hz Hview HR").
    iIntros "Hp Hz HR". case_bool_decide as Hnonempty.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      have Hne : bs ≠ [] by intros ->; done.
      iApply (wps_ub_step _ _ _ _ _ Hp Hz Hne with "Hview Hready HR Hp Htemps Hz").
      iIntros (hd b tl -> Hall) "HR Hp Htemps Hz".
      iDestruct (scan_view_app_at with "Hview") as "[_ #Hrest]".
      iDestruct (scan_view_app_at _ _ _ [b] tl with "Hrest") as "[#Hhead #Htail]".
      rewrite (scan_size_app hd (b :: tl)) -shift_loc_assoc.
      iApply (wps_ub_scalar _ _ _ _ _ _ Hp Hz with "Hhead HR Hp Htemps Hz").
      iIntros (Hb) "HR Hp Htemps Hz".
      have Hfront : ub_ascii [b] by repeat constructor.
      iDestruct (ub_ready_skip _ _ _ Hall with "Hready") as "#Hs".
      iDestruct (ub_ready_skip _ [b] tl Hfront with "Hs") as "#Hlimit".
      have Hsmaller : ltof _ (@length byte) tl (hd ++ b :: tl)%list.
      { unfold ltof. rewrite length_app. simpl. lia. }
      rewrite (scan_size_app [b] tl) -shift_loc_assoc.
      by iApply (IH tl Hsmaller _ with "Htail Hlimit HR Hp Htemps Hz").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump.
      have -> : bs = [] by destruct bs; [done|unfold scan_size in Hnonempty; simpl in Hnonempty; lia].
      iDestruct (forget_pointer _ _ Hp with "Hp") as "Hp".
      iDestruct (forget_pointer _ _ Hz with "Hz") as "Hz".
      by iApply (wps_ub_limit with "Hp Hz Htemps HR").
  Qed.

  Theorem wp_ucs1lib_find_max_char api q R p bs :
    fntbl_entry api impl_ucs1lib_find_max_char -∗
    scan_view_at q R p bs -∗ ub_ready p bs -∗ R -∗
    WP call_pair api p (p +ₗ scan_size bs) {{ ub_result R bs }}.
  Proof.
    iIntros "Hfn Hview Hready HR".
    iApply (wp_ub_frame with "Hfn"). iIntros (f Hp Hz) "Hp Hz Htemps".
    by iApply (wps_ub_loop _ _ _ _ _ Hp Hz with "Hview Hready HR Hp Htemps Hz").
  Qed.

  Corollary wp_ucs1_readonly api q p bs :
    bs ≠ [] -> fntbl_entry api impl_ucs1lib_find_max_char -∗
    ub_ready p bs -∗ p ↦{q} scan_bytes bs -∗
    WP call_pair api p (p +ₗ scan_size bs) {{ ub_result (p ↦{q} scan_bytes bs)%I bs }}.
  Proof.
    iIntros (Hne) "Hfn Hready Hbytes".
    iPoseProof (scan_view_bytes_at q p bs Hne) as "#Hview".
    by iApply (wp_ucs1lib_find_max_char with "Hfn Hview Hready Hbytes").
  Qed.
End Scan.
