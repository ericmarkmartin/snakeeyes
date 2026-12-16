From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import NativeExamples.
From SnakeEyes.CAPI Require Import Unary CFunctions NativeMachine NativePair NativeAdequacy.
From SnakeEyes.Examples.CFunctions Require Import Code CallbackBridge EchoBody.
From SnakeEyes.CPython Require Import ReferenceCode ReferenceWrappers Increment Retain.

Local Open Scope Z_scope.

(* Supply all three CPython definitions at the callback's reference
   entry. No import rule is used to implement the increment. *)
Definition echo_link (syms : symbols) xinc inc (σ : state) :=
  let fns := st_fntbl σ in
  fns !! echo_at syms = Some (method_body syms Echo) ∧
  fns !! increment_at syms = Some (impl_Py_IncRef (fn_loc xinc)) ∧
  fns !! xinc = Some (impl_Py_XINCREF (fn_loc inc)) ∧
  fns !! inc = Some impl_Py_INCREF.

Definition ref_data n (tail : val) : val := i2v n u32 ++ tail.

Definition counted_result (p : loc) n tail v σ :=
  v = val_of_loc p ∧
  (∃ data, val_to_Z data u32 = Some (incremented n) ∧ bytes_at p data σ) ∧
  bytes_at (p +ₗ 4) tail σ.

Lemma low_word_base p : low_word p = p.
Proof. by rewrite /low_word offset_loc_0 /GetMemberLoc /= shift_loc_0. Qed.

Section Echo.
  Context `{!refinedcG Σ}.

  Lemma wp_echo_count syms xinc inc σ p n :
    echo_link syms xinc inc σ ->
    0 < n -> p ≠ NULL_loc ->
    native_functions_at (st_fntbl σ) -∗ low_count p n -∗
    WP callback_call (fn_loc (echo_at syms)) (val_of_loc NULL_loc,p)
      {{ v, ⌜v = val_of_loc p⌝ ∗ low_count p (incremented n) }}.
  Proof.
    iIntros ((Hentry & Hapi & Hxinc & Hinc) Hn Hp) "#Htable Hcount".
    iPoseProof (native_entry _ _ _ Hentry with "Htable") as "Hentry".
    iPoseProof (native_entry _ _ _ Hapi with "Htable") as "Hapi".
    iPoseProof (native_entry _ _ _ Hxinc with "Htable") as "Hxinc".
    iPoseProof (native_entry _ _ _ Hinc with "Htable") as "Hinc".
    iApply (wp_echo_once _ (fn_loc (increment_at syms)) with "Hentry"); first apply val_of_loc_n_length.
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc p) with "Hapi").
    iApply (wp_Py_XINCREF _ _ _ _ _ (val_to_of_loc p) with "Hxinc Hinc").
    rewrite decide_False; last done. iExists n. iFrame "Hcount".
    iSplit; first done. by iIntros "$".
  Qed.

  Lemma wp_echo_observe syms xinc inc σ p n tail :
    echo_link syms xinc inc σ ->
    0 < n -> n ∈ u32 -> p ≠ NULL_loc -> has_layout_loc p (it_layout u32) ->
    (12 ≤ length tail)%nat ->
    native_functions_at (st_fntbl σ) -∗ p ↦ ref_data n tail -∗
    WP callback_call (fn_loc (echo_at syms)) (val_of_loc NULL_loc,p)
      {{ observe_state (counted_result p n tail) }}.
  Proof.
    iIntros (Hlink Hpos Hn Hp Hlayout Hlen) "Htable Hobject".
    iDestruct (heap_mapsto_loc_in_bounds with "Hobject") as "#Hbounds".
    rewrite /ref_data heap_mapsto_app. iDestruct "Hobject" as "[Hword Htail]".
    iAssert (low_count p n) with "[Hword]" as "Hcount".
    { rewrite /low_count low_word_base. iSplitR.
      - iApply (loc_in_bounds_shorten with "Hbounds").
        rewrite /ref_data length_app i2v_length. change (16 ≤ 4 + length tail)%nat. lia.
      - iSplit; first done. iExists (i2v n u32), 1%Qp. iFrame "Hword".
        iPureIntro. split; last by right.
        destruct (val_of_Z_is_Some None u32 n Hn) as [v Hv].
        rewrite /i2v Hv. by apply (val_to_of_Z _ _ _ _ Hv). }
    iPoseProof (wp_echo_count _ _ _ _ _ _ Hlink Hpos Hp with "Htable Hcount") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(-> & _ & _ & Hword)".
    iDestruct "Hword" as (data q [Hdata _]) "Hword".
    iIntros (τ) "Hτ". rewrite low_word_base.
    iDestruct (observe_bytes with "Hτ Hword") as %Hlow.
    iDestruct (observe_bytes with "Hτ Htail") as %Htail.
    rewrite i2v_length in Htail.
    iPureIntro. split; first done. split; last done. by exists data.
  Qed.
End Echo.

Theorem echo_adequate syms xinc inc σ kind p n tail :
  echo_link syms xinc inc σ ->
  alloc_new_blocks vacant_heap kind [p] [ref_data n tail] (st_heap σ) ->
  0 < n -> n ∈ u32 -> p ≠ NULL_loc -> has_layout_loc p (it_layout u32) ->
  (12 ≤ length tail)%nat ->
  adequate (Λ:=c_lang) NotStuck (invoke_c (echo_at syms) (pair_values NULL_loc p))
    σ (counted_result p n tail).
Proof.
  intros Hlink Ha Hpos Hn Hp Hlayout Hlen.
  eapply (native_adequacy nativeΣ); first exact Ha.
  intros G. iIntros "[(Hbytes & _) _] Htable".
  by iApply (wp_echo_observe _ _ _ _ _ _ _ Hlink Hpos Hn Hp Hlayout Hlen with "Htable Hbytes").
Qed.
