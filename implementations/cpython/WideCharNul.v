From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText Memory.
From SnakeEyes.CAPI Require Import Unary Stack Branch WideText.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells SequenceCheck TruthOps UCS4Widen
  WideCharFrame WideCharCall WideCharAllocate WideCharProduce WcslenModel Wcslen.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma wcs_ints s : valid_text s -> Forall (λ c, c ∈ i32) s.
Proof.
  intros Hs. induction Hs as [|c s Hc Hs IH]; first done.
  constructor; last done. unfold codepoint in Hc. change (-2^31 ≤ c ≤ 2^31-1). lia.
Qed.

Lemma wcs_nul_check s :
  bool_decide (wide_prefix s ≠ character_count s) = existsb (Z.eqb 0) s.
Proof.
  have Heq := wide_prefix_full s. destruct (existsb (Z.eqb 0) s).
  - apply bool_decide_true. by intros He; apply Heq in He.
  - apply bool_decide_false. intros Hne. by apply Hne, Heq.
Qed.

Section Check.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition wcslen_spec (api : loc) :=
    (□ ∀ p q s, ⌜has_layout_loc p (it_layout i32) ∧ Forall (λ c, c ∈ i32) s ∧
        character_count s ∈ u64⌝ -∗ p ↦{q} units Wide (terminated s) -∗
      WP call_ptr api p {{ v, ⌜val_to_Z v u64 = Some (wide_prefix s)⌝ ∗
        p ↦{q} units Wide (terminated s) }})%I.

  Theorem wcslen_model api : fntbl_entry api wcslen_body -∗ wcslen_spec api.
  Proof.
    iIntros "#Hfn !>" (p q s [Hp [Hfit Hlimit]]) "Hsrc".
    by iApply (wp_wcslen _ _ _ _ Hp Hfit Hlimit with "Hfn Hsrc").
  Qed.

  Lemma wps_wa_embedded e f h p d s Φ :
    valid_text s -> wcslen_spec (wc_strlen e) -∗ wa_counted token f h p d s None -∗
    (wa_counted token f h p d s None -∗
      WPs Goto (if existsb (Z.eqb 0) s then "#7" else "#8")
        {{ wa_blocks e f true, wa_post f true Φ }}) -∗
    WPs Goto "#6" {{ wa_blocks e f true, wa_post f true Φ }}.
  Proof.
    iIntros (Hvalid) "#Hstrlen ((Ha & Hb & Hx & Hy) & Hslot & %b & %Hptr & Hticket & Hbuf) Hnext".
    destruct Hptr as [Hptr [Hnz Hd]]. rewrite val_to_of_loc in Hptr. injection Hptr as <-.
    iAssert (⌜character_count s ∈ u64⌝)%I as %Hcount.
    { iDestruct "Hy" as "(_ & %v & %Hv & _)". iPureIntro.
      have Hn := val_to_Z_in_range _ _ _ Hv. change (-2^63 ≤ character_count s ≤ 2^63-1) in Hn.
      change (0 ≤ character_count s ≤ 2^64-1). unfold character_count in *. lia. }
    wide_jump. wps_bind. iApply wp_left_operand. iDestruct "Hx" as "[%Hx Hx]".
    iApply (wp_call_pointer _ _ _ _ Hx with "Hx"). iIntros "Hx".
    iPoseProof ("Hstrlen" $! d _ s with "[] Hbuf") as "Hrun"; first by iPureIntro; auto using wcs_ints.
    iApply (wp_wand with "Hrun"). iIntros (v) "[%Hv Hbuf]".
    iApply wp_right_operand. iApply wp_operand. iApply (wp_read_integer with "Hy").
    iIntros (u Hu) "Hy". iApply (wp_integer_cast _ _ _ _ _ Hu Hcount). iIntros (r Hr).
    iApply (wp_int_ne _ _ _ (wide_prefix s) (character_count s)); [done|done|]. iNext.
    rewrite wcs_nul_check. iSpecialize ("Hnext" with "[-]").
    { iFrame "Ha Hb Hx Hy Hslot". iSplit; first done.
      iExists d. iFrame. iPureIntro. split; first apply val_to_of_loc. done. }
    destruct (existsb (Z.eqb 0) s).
    - by iApply (wps_if _ _ _ _ _ _ _ 1).
    - by iApply (wps_if _ _ _ _ _ _ _ 0).
  Qed.
End Check.
