From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import FieldValidity SizeDispatch SequenceCheck TruthDispatch
  Increment CountWord ReserveCells UnicodeModifiable UnicodeJoinFrame UnicodeEmpty
  UnicodeJoinSource UnicodeJoinSources UnicodeConcatPlain UnicodeAppendTyped UnicodeAppendPair
  UnicodeAppendChoice UnicodeAppendProbe UnicodeAppendFresh UnicodeAppend.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeFromCode.

Local Open Scope Z_scope.

Section Shared.
  Context `{!refinedcG Σ}.
  Implicit Types (Q : iProp Σ).

  (* A shared type and one loan of its flags suffice, including
     when the two operand references denote the same object. *)
  Lemma wp_ua_typed api e rt pv p q t flags Q :
    feature flags (1 ≪ 28) = true ->
    p.2 ≠ (empty_unicode rt).2 -> q.2 ≠ (empty_unicode rt).2 ->
    ua_pair_code api e rt -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    pointer_word pv p -∗ uc_types p q rt t flags -∗
    (pointer_word pv p -∗ uc_types p q rt t flags -∗ ua_regular e pv p q (λ _, Q)) -∗
    WP call_pair api pv q {{ _, Q }}.
  Proof.
    iIntros (Hflags Hp Hq) "#Hcode Hrt Hslot Htypes Hnext".
    iPoseProof "Hcode" as "(_ & #Htype & _)".
    iApply (wp_ua_regular _ _ _ _ _ _ _ _ Hp Hq with
      "Hcode Hrt [] [] [] Hslot Htypes Hnext").
    - iApply (ua_text_from _ _ _ t _ Hflags with "Htype").
      iIntros "!> [[[$ Hq] Hz] $] [Hp Hf]". by iFrame.
    - iApply (ua_text_from _ _ _ t _ Hflags with "Htype").
      iIntros "!> [[[Hp $] Hz] $] [Hq Hf]". by iFrame.
    - iDestruct (uc_tags_live p q (empty_unicode rt) t) as "(_ & _ & #Hz)".
      iApply (valid_inside _ _ _ with "[] Hz"). by iIntros "!> [$ _]".
  Qed.

  Lemma ua_shared_measure e u pv p q x y n Q :
    n ≠ 1 -> uj_count x y ≤ max_int i64 ->
    fntbl_entry (uj_length (ua_common e)) ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    unique_entries u (ua_modifiable e) -∗
    uj_sources p q x y -∗ low_count p n -∗ upper_half p -∗
    (uj_sources p q x y -∗ low_count p n -∗ upper_half p -∗
       ua_fresh e pv p q (ui_count x) (ui_count y) (λ _, Q)) -∗
    ua_regular e pv p q (λ _, Q).
  Proof.
    iIntros (Hshared Hlimit) "#Hlength #Hunique Hsrc Hlo Hhi Hnext".
    iApply (uj_measure_pair with "Hlength Hsrc"). iIntros "Hsrc". rewrite decide_False; last lia.
    iExists (low_count p n ∗ upper_half p)%I, false. iFrame "Hlo Hhi".
    iSplit; first by iApply (ua_shared_guard _ _ _ _ _ Hshared with "Hunique").
    iIntros "[Hlo Hhi]". by iApply ("Hnext" with "Hsrc Hlo Hhi").
  Qed.
End Shared.
