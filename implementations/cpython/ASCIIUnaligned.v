From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ASCIIPrefix ASCIIMemory ASCIICursors
  ASCIITests ASCIIFrame ASCIIStep.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Unaligned.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_scan_unaligned copy f R p bs Φ :
    has_layout_loc (sc_p f) void* -> has_layout_loc (sc_end f) void* ->
    scan_view R p bs -∗ scan_guards p bs -∗ R -∗
    sc_p f ↦ val_of_loc p -∗ scan_scratch f -∗ sc_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
    (R -∗ sc_p f ↦ val_of_loc (p +ₗ scanned bs) -∗ scan_scratch f -∗
      sc_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
      WPs Goto "#4" {{ scan_blocks copy f, Φ }}) -∗
    WPs Goto "#2" {{ scan_blocks copy f, Φ }}.
  Proof.
    intros Hp Hz. revert p.
    induction bs as [bs IH] using (well_founded_induction (well_founded_ltof _ (@length byte))).
    intros p. iIntros "#Hview #Hguard HR Hp Hscratch Hz Hnext".
    scan_jump. wps_bind. iApply (wp_scan_compare _ _ _ _ _ false _ Hp Hz with "Hp Hz Hview HR").
    iIntros "Hp Hz HR". case_bool_decide as Hnonempty.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      have Hne : bs ≠ [] by intros ->; done.
      iApply (wps_scan_step _ _ _ _ _ _ Hp Hz Hne with "Hview Hguard HR Hp Hscratch Hz").
      iIntros (hd tl -> Hall) "HR Hp Hscratch Hz". destruct tl as [|b tl].
      + rewrite app_nil_r /scanned (scan_prefix_ascii _ Hall).
        by iApply ("Hnext" with "HR Hp Hscratch Hz").
      + iDestruct (scan_view_app with "Hview") as "[_ #Hrest]".
        iDestruct (scan_view_app _ _ [b] tl with "Hrest") as "[#Hhead #Htail]".
        scan_jump. iApply (wps_scan_test _ _ _ _ _ _ _ _ _ Hp with "Hp Hhead HR").
        iIntros "Hp HR". destruct (decide (byte_val b < 128)) as [Hb|Hb].
        * scan_jump. scan_jump. iDestruct (scan_end_bounds with "Hhead HR") as "#Hb".
          iApply (wps_advance _ _ 1 _ _ _ Hp with "Hp Hb"); first done. iIntros "Hp".
          have Hfront : Forall (λ x, byte_val x < 128) [b] by constructor; [done|constructor].
          iDestruct (scan_guards_app _ _ _ Hall with "Hguard") as "#Hguards".
          iDestruct (scan_guards_app _ [b] tl Hfront with "Hguards") as "#Hlimit".
          have Hsmaller : ltof _ (@length byte) tl (hd ++ b :: tl)%list.
          { unfold ltof. rewrite length_app. simpl. lia. }
          rewrite (scan_size_app hd (b :: tl)) (scan_size_app [b] tl)
            (scanned_app hd _ Hall) (scanned_app [b] tl Hfront) -!shift_loc_assoc.
          iApply (IH tl Hsmaller _ with "Htail Hlimit HR Hp Hscratch Hz").
          iIntros "HR Hp Hscratch Hz". by iApply ("Hnext" with "HR Hp Hscratch Hz").
        * scan_jump.
          have Hstop : scan_prefix (b :: tl) = [] by cbn [scan_prefix]; rewrite decide_False.
          rewrite /scanned (scan_prefix_app hd _ Hall) Hstop app_nil_r.
          by iApply ("Hnext" with "HR Hp Hscratch Hz").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      have Heq : bs = [] by destruct bs; [done|unfold scan_size in Hnonempty; simpl in Hnonempty; lia].
      subst bs. change (scanned []) with 0. rewrite shift_loc_0.
      by iApply ("Hnext" with "HR Hp Hscratch Hz").
  Qed.
End Unaligned.
