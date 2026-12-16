From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Unary Stack WideText.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UCS4Room MemCopyModel WcslenModel.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Length.
  Context `{!refinedcG Σ}.

  Lemma wcs_split p q c s :
    p ↦{q} units Wide (terminated (c :: s)) ⊣⊢
    p ↦{q} i2v c i32 ∗ ucs_advance p 1 ↦{q} units Wide (terminated s).
  Proof.
    have -> : units Wide (terminated (c :: s)) = (i2v c i32 ++ units Wide (terminated s))%list by done.
    by rewrite heap_mapsto_app i2v_length.
  Qed.

  Lemma wps_wcs_loop a k p i q s (Φ : val -> iProp Σ) :
    has_layout_loc p (it_layout i32) -> Forall (λ c, c ∈ i32) s ->
    i + character_count s ∈ u64 -> pointer_word a p -∗ integer_field k u64 i -∗
    p ↦{q} units Wide (terminated s) -∗
    (∀ v, ⌜val_to_Z v u64 = Some (i + wide_prefix s)%Z⌝ -∗
      a ↦|void*| -∗ k ↦|it_layout u64| -∗ p ↦{q} units Wide (terminated s) -∗ Φ v) -∗
    WPs Goto "test" {{ wcslen_blocks a k, Φ }}.
  Proof.
    revert p i. induction s as [|c s IH]; intros p i Hp Hfit Hlimit;
      iIntros "Ha Hk Hbuf Hnext".
    - have Hz : units Wide (terminated []) = i2v 0 i32 by done.
      rewrite Hz. iApply (wps_wcs_probe _ _ _ _ 0 _ Hp ltac:(done) with "Ha Hbuf").
      iIntros "Ha Hbuf". iApply (wps_wcs_done with "Ha Hk"). iIntros (v Hv) "Ha Hk".
      rewrite /= Z.add_0_r. by iApply ("Hnext" with "[] Ha Hk Hbuf").
    - inversion Hfit as [|? ? Hc Hs]; subst.
      iEval (rewrite wcs_split) in "Hbuf". iDestruct "Hbuf" as "[Hc Htail]".
      iApply (wps_wcs_probe _ _ _ _ _ _ Hp Hc with "Ha Hc"). iIntros "Ha Hc".
      have Hpre : wide_prefix (c :: s) = (if 0 =? c then 0 else 1 + wide_prefix s) by done.
      destruct (0 =? c) eqn:Hz.
      + iApply (wps_wcs_done with "Ha Hk"). iIntros (v Hv) "Ha Hk".
        iApply ("Hnext" with "[] Ha Hk [Hc Htail]").
        { by rewrite Hpre Z.add_0_r. }
        rewrite wcs_split. by iFrame.
      + iDestruct (heap_mapsto_loc_in_bounds_0 with "Htail") as "#Hb".
        iAssert (⌜i ∈ u64⌝)%I as %Hi.
        { iDestruct "Hk" as "(_ & %v & %Hv & _)". iPureIntro. by eapply val_to_Z_in_range. }
        have Hlen : i + character_count (c :: s) = i + 1 + character_count s.
        { rewrite /character_count length_cons Nat2Z.inj_succ. lia. }
        rewrite Hlen in Hlimit. have Hinc : i + 1 ∈ u64.
        { rewrite /character_count in Hlimit. destruct Hi, Hlimit. split; lia. }
        iApply (wps_wcs_step _ _ _ _ _ Hinc with "Hb Ha Hk"). iIntros "Ha Hk".
        iApply (IH _ _ (ucs_alignment p 1 Hp) Hs Hlimit with "Ha Hk Htail").
        iIntros (v Hv) "Ha Hk Htail".
        iApply ("Hnext" with "[] Ha Hk [Hc Htail]").
        { by rewrite Hpre Z.add_assoc. }
        rewrite wcs_split. by iFrame.
  Qed.

  (* This model applies to signed wchar_t arrays, including those which
     contain values outside Unicode or a zero before their final element. *)
  Theorem wp_wcslen api p q s :
    has_layout_loc p (it_layout i32) -> Forall (λ c, c ∈ i32) s ->
    character_count s ∈ u64 ->
    fntbl_entry api wcslen_body -∗ p ↦{q} units Wide (terminated s) -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v u64 = Some (wide_prefix s)⌝ ∗
      p ↦{q} units Wide (terminated s) }}.
  Proof.
    iIntros (Hp Hfit Hlimit) "Hfn Hbuf".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|k [|? ?]]; try discriminate.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "[Hk _]".
      iExists (λ v, a ↦|void*| ∗ k ↦|it_layout u64| ∗
        ⌜val_to_Z v u64 = Some (wide_prefix s)⌝ ∗ p ↦{q} units Wide (terminated s))%I.
      iSplitL; last first.
      { iIntros (v) "(Ha & Hk & Hv & Hbuf)". iFrame. iSplit; done. }
      copy_jump. iApply (wps_set_integer k u64 (i2v 0 u64) 0 _ _ _ ltac:(done) with "Hk"). iIntros "Hk".
      iApply (wps_wcs_loop a k p 0 _ _ _ Hp Hfit Hlimit with "[$Ha] Hk Hbuf"); first done.
      iIntros (v Hv) "Ha Hk Hbuf". by iFrame.
  Qed.
End Length.
