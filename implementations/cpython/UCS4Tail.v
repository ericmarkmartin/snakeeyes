From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch WideText.
From SnakeEyes.CPython Require Import UCS4Frame UCS4Entry UCS4Header UCS4Room
  ReserveCells IntegerCell.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Tail.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ucs_idle f :=
    (uf_string f ↦|void*| ∗ uf_cap f ↦|it_layout i64| ∗ uf_need f ↦|it_layout i64|)%I.

  Lemma forget_ucs_counts f cap need : ucs_counts f cap need -∗ ucs_idle f.
  Proof.
    iIntros "(Ha & Hcap & Hneed)". iDestruct (forget_integer with "Hcap") as "Hcap".
    iDestruct (forget_integer with "Hneed") as "Hneed". by iFrame.
  Qed.

  Lemma forget_ucs_data f p d width n flag :
    ucs_idle f -∗ ucs_data f p d width n flag -∗ ucs_params f ∗ header_space f.
  Proof.
    iIntros "(Ha & Hcap & Hneed) (Hp & Hd & Hk & Hn & Hf)".
    iDestruct (forget_word with "Hp") as "Hp".
    iDestruct (forget_word with "Hd") as "Hd".
    iDestruct (forget_integer with "Hk") as "Hk".
    iDestruct (forget_integer with "Hn") as "Hn".
    iDestruct (forget_integer with "Hf") as "Hf". by iFrame.
  Qed.

  Definition ucs_tail p (s : text) flag :=
    (if bool_decide (flag ≠ 0)
     then ucs_advance p (length s) ↦|it_layout u32|
     else emp)%I.

  Lemma split_ucs_tail p (s : text) flag :
    ucs_room p (length (required (bool_decide (flag ≠ 0)) s)) -∗
    ucs_room p (length s) ∗ ucs_tail p s flag.
  Proof.
    rewrite /ucs_tail /required. destruct (bool_decide (flag ≠ 0)); last by iIntros "$".
    rewrite /terminated length_app ucs_split. iIntros "[$ Hz]". by iApply ucs_word.
  Qed.

  (* Short buffers zero index 0. Successful terminated writes instead
     zero index len. Only the width of the index expression differs. *)
  Lemma wps_ucs_zero a p it idx i (P : iProp Σ) s Q Φ :
    (∀ Ψ : val -> iProp Σ, (∀ v, ⌜val_to_Z v it = Some i⌝ -∗ P -∗ Ψ v) -∗ WP idx {{ Ψ }}) -∗
    pointer_word a p -∗ (p offset{it_layout u32}ₗ i) ↦|it_layout u32| -∗
    (P -∗ pointer_word a p -∗ (p offset{it_layout u32}ₗ i) ↦ i2v 0 u32 -∗ WPs s {{ Q, Φ }}) -∗
    WPs (((!{PtrOp} (Val a)) at_offset{it_layout u32, PtrOp, IntOp it} idx)
           <-{IntOp u32} Val (i2v 0 u32); s) {{ Q, Φ }}.
  Proof.
    iIntros "Hidx [%Ha Ha] Hz Hnext".
    iAssert (loc_in_bounds (p offset{it_layout u32}ₗ i) 0) as "#Hend".
    { iDestruct "Hz" as (old) "(_ & _ & Hold)". by iApply heap_mapsto_loc_in_bounds_0. }
    wps_bind. wp_bind. iApply "Hidx". iIntros (v Hv) "HP".
    wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset _ _ _ _ _ i with "Hend"); [apply val_to_of_loc|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp u32) with "Hz"); first done.
    iIntros (_) "Hz". by iApply ("Hnext" with "HP [$Ha] Hz").
  Qed.

  Lemma wps_ucs_return e f p d width n flag Φ :
    ucs_idle f -∗ ucs_data f p d width n flag -∗ worker_space f -∗
    Φ (val_of_loc p) -∗ WPs Goto "#4" {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros "Hidle ((%Ha & Ha) & Hrest) Hspace Hout". ucs_jump. wps_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wps_return. iDestruct (forget_ucs_data f p d width n flag
      with "Hidle [$Ha $Hrest]") as "[Hargs Hheader]"; first done.
    by iFrame.
  Qed.

  Theorem wps_ucs_finish e f p d width s flag Φ :
    ucs_idle f -∗ ucs_data f p d width (character_count s) flag -∗ worker_space f -∗
    p ↦ units UCS4 s -∗ ucs_tail p s flag -∗
    (p ↦ units UCS4 (required (bool_decide (flag ≠ 0)) s) -∗ Φ (val_of_loc p)) -∗
    WPs Goto "#3" {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros "Hidle (Hp & Hd & Hk & Hn & Hf) Hspace Hpre Htail Hnext".
    ucs_jump. wps_bind. iApply (wp_read_integer with "Hf"). iIntros (v Hv) "Hf".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). rewrite /ucs_tail /required.
    destruct (bool_decide (flag ≠ 0)).
    - ucs_jump. wps_bind. iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
      iApply (wps_ucs_zero _ _ _ _ (character_count s)
        (integer_field (uf_len f) i64 (character_count s)) with "[Hn] Hp Htail").
      { iIntros (Ψ). by iApply (wp_read_integer with "Hn"). }
      iIntros "Hn Hp Hzero".
      iApply (wps_ucs_return _ _ _ d width _ _ _ with "Hidle [$Hp $Hd $Hk $Hn $Hf] Hspace").
      iApply "Hnext". rewrite /terminated ucs_join. iFrame "Hpre".
      change (units UCS4 [0]) with (i2v 0 u32). done.
    - ucs_jump. iApply (wps_ucs_return _ _ _ d width _ _ _
        with "Hidle [$Hp $Hd $Hk $Hn $Hf] Hspace"). by iApply "Hnext".
  Qed.
End Tail.
