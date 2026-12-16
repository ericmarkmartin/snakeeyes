From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack StatefulDecode.
From SnakeEyes.CPython Require Import UTF8Frame UTF8Count UTF8Start UTF8Allocation.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Finish.
  Context `{!refinedcG Σ}.

  Lemma wps_utf8_full e f p iv n out u saved (Φ : val -> iProp Σ) :
    uf_layout f -> val_to_Z iv i64 = Some n ->
    uf_inputs f (p +ₗ n) iv out -∗ uf_storage f p n u -∗ count_slot out saved -∗
    (count_post out saved (full_count saved n) -∗ Φ (val_of_loc u)) -∗
    WPs Goto "#57" {{ utf8_blocks e f, uf_post f Φ }}.
  Proof.
    iIntros (Hl Hi) "(Hs & Hn & Hout) Hmem Hslot Hnext".
    have [_ [Hn Hout]] := Hl.
    iAssert (uf_n f ↦ iv -∗ uf_consumed f ↦ val_of_loc out -∗
      count_post out saved (full_count saved n) -∗
      WPs Goto "#58" {{ utf8_blocks e f, uf_post f Φ }})%I
      with "[Hs Hmem Hnext]" as "Hdone".
    { iIntros "Hn Hout Hslot". utf8_jump. wps_bind.
      iDestruct "Hmem" as "(%Hmem & Hbase & Hend & Hu)".
      iApply (wp_ptr_local _ _ _ (proj2 (proj2 Hmem)) with "Hu"). iIntros "Hu".
      iPoseProof (forget_storage f p n u with "[$Hbase $Hend $Hu]") as "Hlocals"; first done.
      iApply wps_return.
      iApply (uf_close _ _ _ _ _ _ _ Hl Hi with "[$Hs $Hn $Hout] Hlocals").
      by iApply "Hnext". }
    utf8_jump. iApply (wps_count_guard _ _ _ _ _ _ _ _ Hout with "Hout Hslot").
    iIntros "Hout Hslot". destruct saved as [old|].
    - utf8_jump. wps_bind. iApply (wp_int_local _ _ _ _ _ Hn Hi with "Hn"). iIntros "Hn".
      wps_bind. iApply (wp_ptr_local _ _ _ Hout with "Hout"). iIntros "Hout".
      iApply (wps_count_write _ _ _ _ _ _ _ Hi with "Hslot").
      by iApply ("Hdone" with "Hn Hout").
    - utf8_jump. by iApply ("Hdone" with "Hn Hout Hslot").
  Qed.
End Finish.
