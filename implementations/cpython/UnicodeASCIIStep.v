From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Ssize.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeJoinSource UnicodeLocalRead
  UnicodeASCIIFrame UnicodeASCIICursor UnicodeASCIIRight UnicodeASCIILeft UnicodeASCIIGuard.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Section Step.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Lemma wps_uca_increment e a b f i n Φ :
    i < n -> n ∈ i64 ->
    integer_field (f "i") i64 i -∗
    (integer_field (f "i") i64 (i+1) -∗ WPs Goto "#14" {{ uca_blocks e a b f, Φ }}) -∗
    WPs Goto "__cerb_continue0" {{ uca_blocks e a b f, Φ }}.
  Proof.
    iIntros (Hlt Hn) "(%Hl & %v & %Hv & Hi) Hnext". uca_go.
    iApply (wps_increment _ _ _ _ _ _ _ Hl Hv Hlt Hn with "Hi").
    iIntros (w Hw) "Hi". iApply "Hnext". iSplit; first done. iExists w. by iFrame.
  Qed.

  Lemma wps_uca_visit e a b f p x s q β bs i c y Φ :
    0 ≤ i -> (s ++ [0]) !! Z.to_nat i = Some c -> (bs ++ [byte0]) !! Z.to_nat i = Some y ->
    unicode_indexed (uca_read e) p x (s ++ [0]) (uj_source p x ∗ uca_end p x) -∗
    uca_side f p x -∗ f "chr" ↦|it_layout u32| -∗ uj_source p x -∗ uca_end p x -∗
    uca_right b (f "i") q β bs i -∗
    (uca_side f p x -∗ integer_field (f "chr") u32 c -∗ uj_source p x -∗ uca_end p x -∗
      uca_right b (f "i") q β bs i -∗
      WPs Goto (if uca_continue c (byte_val y) then "#28" else "#27")
        {{ uca_blocks e a b f, Φ }}) -∗
    WPs Goto "#14" {{ uca_blocks e a b f, Φ }}.
  Proof.
    iIntros (Hi Hs Hy) "#Hread Hside Hc Hs Hend (Hb & Hi & Hstr) Hnext".
    iPoseProof (read_uca_load e f _ _ _ _ _ Hi Hs with "Hread") as "#Hget".
    iPoseProof (read_uca_guard b f q β bs i c y Hi Hy) as "#Htest".
    uca_go. iApply (wps_if _ _ _ _ _ _ _ 1); first done. uca_go.
    wps_bind. iApply ("Hget" with "[$Hside $Hs $Hend $Hi]").
    iIntros (v Hv) "(Hside & [Hs Hend] & Hi)".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hc"). iIntros "Hc".
    wps_bind. iApply ("Htest" with "[$Hc $Hb $Hi $Hstr]"). iIntros (w Hw) "[Hc HR]".
    iApply wps_if; first exact Hw. iSpecialize ("Hnext" with "Hside Hc Hs Hend HR").
    by destruct (uca_continue c (byte_val y)).
  Qed.
End Step.
