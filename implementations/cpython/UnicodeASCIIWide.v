From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary StringBuffers.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell Payload UnicodeClass
  UnicodeJoinSource UnicodeJoinText UnicodeRegisters UnicodeSliceLoan UnicodeCompareInit
  UnicodeASCIIFrame UnicodeASCIICursor UnicodeASCIILeft UnicodeASCIILoop.
Require SnakeEyes.CPython.UnicodeReadCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Wide.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Lemma uj_source_signed p x s :
    uj_text x s -> uj_source p x -∗ ⌜character_count s ∈ i64⌝.
  Proof.
    iIntros ([Hn _]) "(_ & (_ & _ & %α & %v & %Hv & _) & _)".
    iPureIntro. rewrite /character_count -Hn. exact (val_to_Z_in_range _ _ _ Hv).
  Qed.

  Lemma wps_uca_wide e a b f p x s q β bs Φ :
    uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) -> byte0 ∉ bs ->
    reads_ptr (uj_source p x) (call_ptr (uca_data e) p) (ui_payload p x) -∗
    reads_size (uj_source p x) (call_ptr (uca_length e) p) (character_count s) -∗
    fntbl_entry (uca_read e) UnicodeReadCode.impl_PyUnicode_READ -∗
    pointer_word a p -∗ pointer_word b q -∗ integer_field (f "kind") i32 (class_kind (ui_class x)) -∗
    uca_wide_slots f -∗ uj_source p x -∗ uca_end p x -∗ q ↦{β} terminated bs -∗
    (pointer_word a p -∗ pointer_word b q -∗ f "kind" ↦|it_layout i32| -∗ uca_wide_slots f -∗
      uj_source p x -∗ uca_end p x -∗ q ↦{β} terminated bs -∗
      Φ (i2v (compare_wide_ascii s (byte_val <$> bs)) i32)) -∗
    WPs Goto "#13" {{ uca_blocks e a b f, Φ }}.
  Proof.
    iIntros (Hx Hlayout Hclean) "#Hdata #Hlength #Hread Ha Hb Hk (Hd & Hi & Hc) Hs Hend Hstr Hnext".
    iDestruct (uj_source_signed _ _ _ Hx with "Hs") as %Hn.
    iPoseProof (uca_terminated_read _ _ _ _ Hx Hlayout with "Hread") as "#Hget".
    uca_go. iApply (wps_uo_data with "Hdata Ha Hd Hs"). iIntros "Ha Hd Hs".
    iApply (wps_set_cast _ _ _ 0 with "Hi"); [done|done|]. iIntros "Hi".
    iApply (wps_uca_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hn (uca_first _) (uca_first _) Hclean
      with "Hlength Hget Ha [$Hk $Hd] Hc Hs Hend [$Hb $Hi $Hstr]").
    iIntros (j) "Ha [Hk Hd] Hc Hs Hend (Hb & Hi & Hstr)".
    iApply ("Hnext" with "Ha Hb [Hk] [Hd Hi Hc] Hs Hend Hstr"); first by iApply forget_integer.
    iFrame "Hc". iSplitL "Hd"; [by iApply forget_word|by iApply forget_integer].
  Qed.
End Wide.
