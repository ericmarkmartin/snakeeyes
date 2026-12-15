From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed Stack Branch.
From SnakeEyes.CPython Require Import Fields Thread TruthOps SequenceCheck ReferenceWrappers
  GCNewCode GCType GCPreHeader GenericCode GenericFrame.

Local Open Scope string_scope.

Definition generic_blocks track alloc test a b c :=
  indexed_blocks (impl_PyType_GenericAlloc track alloc test) "type" "nitems" "obj" a b c.

Lemma generic_control track alloc test a b c :
  let code := generic_blocks track alloc test a b c in
  code !! "#1" = Some (if{IntOp i32, Some "#2"}:
    Call (Val test) [(use{PtrOp} (Val a)); feature_bit_expr 14]
    then Goto "#3" else Goto "#4")%E /\
  code !! "#2" = Some (Return (use{PtrOp} (Val c)))%E /\
  code !! "#3" = Some (expr: (Call (Val track) [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val c))]);
                        Goto "#2")%E /\
  code !! "#4" = Some (Goto "#2") /\
  code !! "#5" = Some (Return (Val NULL_loc)) /\
  code !! "#6" = Some (Goto "#1").
Proof. done. Qed.

Section Track.
  Context `{!refinedcG Σ}.
  Implicit Types (R : loc -> iProp Σ).

  Definition finish_alloc track p flags R : iProp Σ :=
    if feature flags 16384 then (WP call_ptr track p {{ _, R p }})%I else R p.

  Definition pending_alloc h track R (v : val) : iProp Σ :=
    (∃ p, ⌜v = val_of_loc p⌝ ∗
      if decide (p = NULL_loc) then R p else
        loc_in_bounds p 0 ∗ ∃ flags, collector_flags h flags ∗
          (collector_flags h flags -∗ finish_alloc track p flags R))%I.

  Definition allocation_result R (v : val) :=
    (∃ p, ⌜val_to_loc v = Some p⌝ ∗ R p)%I.

  Lemma wps_generic_return (c p : loc) (code : gmap label stmt) (Φ : val -> iProp Σ) :
    code !! "#2" = Some (Return (use{PtrOp} (Val c)))%E ->
    has_layout_loc c void* -> c ↦ val_of_loc p -∗ (c ↦|void*| -∗ Φ (val_of_loc p)) -∗
    WPs Goto "#2" {{ code, Φ }}.
  Proof.
    iIntros (H2 Hc) "Hc Hnext". iApply wps_goto; first done. iNext. wps_bind.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply wps_return. iApply "Hnext". by iApply (forget_pointer with "Hc").
  Qed.

  Lemma wp_generic_track api track alloc test h i n R :
    val_to_Z i i64 = Some n ->
    fntbl_entry api (impl_PyType_GenericAlloc track alloc test) -∗
    fntbl_entry test impl__PyType_HasFeature -∗
    WP call_index alloc h i {{ pending_alloc h track R }} -∗
    WP call_index api h i {{ allocation_result R }}.
  Proof.
    iIntros (Hi) "Hfn Htest Halloc".
    iApply (wp_index_local "type" "nitems" "obj" i64 void* with "Hfn");
      [done|done|done|exact Hi|].
    iIntros (a b c Ha Hb) "Ha Hb Hc".
    destruct (generic_control track alloc test a b c) as (H1 & H2 & H3 & H4 & H5 & H6).
    fold (generic_blocks track alloc test a b c).
    iApply wps_goto; first by rewrite /generic_blocks /indexed_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
    iApply (wp_wand with "Halloc"). iIntros (r) "H".
    iDestruct "H" as (p ->) "Hpending".
    iApply (wps_store _ _ _ PtrOp with "Hc"); first apply val_of_loc_n_length.
    iIntros (Hc) "Hc". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    destruct (decide (p = NULL_loc)) as [->|Hnz].
    - iApply (Thread.wp_is_null _ _ (val_to_of_loc _)).
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply wps_goto; first exact H5. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      rewrite /indexed_post. iFrame "Ha Hb Hc". iExists NULL_loc.
      iSplit; first by iPureIntro; apply val_to_of_loc. done.
    - iDestruct "Hpending" as "[#Hp Hflags]".
      iApply (wp_test_nonnull with "Hp"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply wps_goto; first exact H6. iNext. iApply wps_goto; first exact H1. iNext.
      iDestruct "Hflags" as (flags) "[Hflags Hnext]".
      wps_bind. iApply (wp_gc_test test a h flags (feature_bit_expr 14) 16384 _ Ha
        with "Htest Ha Hflags []"); first iApply wp_gc_mask.
      iIntros (u Hu) "Ha Hflags".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iSpecialize ("Hnext" with "Hflags"). iEval (rewrite /finish_alloc) in "Hnext".
      iApply (wps_if _ _ _ _ _ _ _ _ Hu).
      destruct (feature flags 16384); simpl.
      + iApply wps_goto; first exact H3. iNext. wps_bind.
        iApply wp_call_bind. iApply @wp_value. simpl.
        iApply wp_operand. iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
        iApply wp_cast_loc; first apply val_to_of_loc. iNext.
        iApply (wp_wand with "Hnext"). iIntros (ignored) "HR".
        iApply wps_exprs. iApply step_fupd_intro => //. iNext.
        iApply (wps_generic_return _ _ _ _ H2 Hc with "Hc"). iIntros "Hc".
        rewrite /indexed_post. iFrame. by iPureIntro; apply val_to_of_loc.
      + iApply wps_goto; first exact H4. iNext.
        iApply (wps_generic_return _ _ _ _ H2 Hc with "Hc"). iIntros "Hc".
        rewrite /indexed_post. iFrame. by iPureIntro; apply val_to_of_loc.
  Qed.
End Track.
