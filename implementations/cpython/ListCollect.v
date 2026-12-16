From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields Thread ReferenceWrappers IndexedFrame
  SingleFrame ListCollectCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section List.
  Context `{!refinedcG Σ}.

  Definition collect_status drop p (Φ : val -> iProp Σ) v :=
    ((⌜v = val_of_loc NULL_loc⌝ ∗
      WP call_ptr drop p {{ _, Φ (val_of_loc NULL_loc) }}) ∨
     (∃ rv, ⌜v = val_of_loc rv⌝ ∗ loc_in_bounds rv 0 ∗
       WP call_ptr drop rv {{ _, Φ (val_of_loc p) }}))%I.

  Definition collect_new extend drop q (Φ : val -> iProp Σ) v :=
    ((⌜val_to_loc v = Some NULL_loc⌝ ∗ Φ (val_of_loc NULL_loc)) ∨
     (∃ p, ⌜v = val_of_loc p⌝ ∗ loc_in_bounds p 0 ∗
       WP call_pair extend p q {{ collect_status drop p Φ }}))%I.

  (* A failing _PyList_Extend releases the new list. Success releases
     the method result and returns the original allocation to the caller. *)
  Lemma wps_collect_extend make drop extend null a b c p q Φ :
    let fn := impl_PySequence_List make drop extend null in
    has_layout_loc a void* -> has_layout_loc b void* ->
    a ↦ val_of_loc q -∗ b ↦ val_of_loc p -∗ c ↦|void*| -∗
    WP call_pair extend p q {{ collect_status drop p Φ }} -∗
    WPs Goto "#2" {{ single_blocks fn "v" a [b;c], single_post fn a [b;c] Φ }}.
  Proof.
    intros fn Ha Hb. subst fn. iIntros "Ha Hb Hc Hextend".
    single_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local b p Hb) as "#Hself". iPoseProof (read_cast with "Hself") as "#Hresult".
    iApply ("Hresult" with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_wand with "Hextend"). iIntros (v) "[[-> Hdrop]|Hrv]".
    - iApply (wps_store _ _ _ PtrOp with "Hc"); first apply val_of_loc_n_length.
      iIntros (Hc) "Hc". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iApply (wp_is_null _ _ (val_to_of_loc NULL_loc)).
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. single_jump.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply ("Hresult" with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hdrop"). iIntros (ignored) "HΦ".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      rewrite /single_post /indexed_locals /=. by iFrame.
    - iDestruct "Hrv" as (rv ->) "[#Hlive Hdrop]".
      iApply (wps_store _ _ _ PtrOp with "Hc"); first apply val_of_loc_n_length.
      iIntros (Hc) "Hc". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iApply (wp_test_nonnull with "Hlive").
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. single_jump. single_jump.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_local c rv Hc) as "#Hlocal".
      iPoseProof (read_cast with "Hlocal") as "#Hrv".
      iApply ("Hrv" with "Hc"). iIntros "Hc".
      iApply (wp_wand with "Hdrop"). iIntros (ignored) "HΦ".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      wps_bind. iApply ("Hself" with "Hb"). iIntros "Hb". iApply wps_return.
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      rewrite /single_post /indexed_locals /=. by iFrame.
  Qed.

  Theorem wp_PySequence_List make drop extend null api q Φ :
    fntbl_entry api (impl_PySequence_List make drop extend null) -∗ loc_in_bounds q 0 -∗
    WP Call (Val make) [Val (i2v 0 i64)] {{ collect_new extend drop q Φ }} -∗
    WP call_ptr api q {{ Φ }}.
  Proof.
    iIntros "Hapi #Hq Hmake".
    iApply (wp_single_frame _ "v" with "Hapi"); [done|done|].
    iIntros (a locals Ha) "Ha Hlocals". iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|b [|c [|? ?]]]; try discriminate.
    iDestruct "Hlocals" as "(Hb & Hc & _)".
    single_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_test_nonnull with "Hq"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    single_jump. single_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_wand with "Hmake"). iIntros (v) "[[%Hv HΦ]|Hnew]".
    - iApply (wps_store _ _ _ PtrOp with "Hb"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
      iIntros (Hb) "Hb". wps_bind. iApply wp_left_operand.
      iApply (wp_reference_load _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
      iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      single_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_reference _ _ _ Hb Hv with "Hb") as "Hb".
      rewrite /single_post /indexed_locals /=. by iFrame.
    - iDestruct "Hnew" as (p ->) "[#Hp Hextend]".
      iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
      iIntros (Hb) "Hb". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_test_nonnull with "Hp"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      single_jump. by iApply (wps_collect_extend _ _ _ _ _ _ _ _ _ _ Ha Hb
        with "Ha Hb Hc Hextend").
  Qed.

  Lemma wp_PySequence_List_null make drop extend null api Φ :
    fntbl_entry api (impl_PySequence_List make drop extend null) -∗
    WP Call (Val null) [] {{ Φ }} -∗ WP call_ptr api NULL_loc {{ Φ }}.
  Proof.
    iIntros "Hapi Hnull".
    iApply (wp_single_frame _ "v" with "Hapi"); [done|done|].
    iIntros (a locals Ha) "Ha Hlocals". iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|b [|c [|? ?]]]; try discriminate.
    single_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_is_null _ _ (val_to_of_loc NULL_loc)). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    single_jump. wps_bind. iApply (wp_wand with "Hnull"). iIntros (v) "HΦ".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    rewrite /single_post. by iFrame.
  Qed.
End List.
