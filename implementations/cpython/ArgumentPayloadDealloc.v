From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch IntBranch.
From SnakeEyes.CPython Require Import Fields SingleFrame ReserveCells ArgumentPayloadCode
  ArgumentPayloadAccess.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Dealloc.
  Context `{!refinedcG Σ}.

  Lemma wps_payload_field a p name x (drop : loc) next blocks Φ (K : iProp Σ) :
    has_layout_loc a void* ->
    is_Some (index_of (sl_members struct_ArgumentPayload) name) ->
    loc_in_bounds p (ly_size struct_ArgumentPayload) -∗ a ↦ val_of_loc p -∗
    pointer_word (p at{struct_ArgumentPayload}ₗ name) x -∗
    WP call_ptr drop x {{ _, K }} -∗
    (a ↦ val_of_loc p -∗ pointer_word (p at{struct_ArgumentPayload}ₗ name) x -∗
      K -∗ WPs next {{ blocks, Φ }}) -∗
    WPs (expr: Call (Val drop) [payload_field a name]; next) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hname) "#Hb Ha Hx Hdrop Hnext".
    iPoseProof (read_payload_field _ _ _ _ Ha Hname with "Hb") as "#Hread".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hread" with "[$Ha $Hx]"). iIntros "[Ha Hx]".
    iApply (wp_wand with "Hdrop"). iIntros (ignored) "HK".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    by iApply ("Hnext" with "Ha Hx HK").
  Qed.

  (* Only the nonnegative branch can consume a field or release
     storage. The finalizer may have changed any of the fields. *)
  Definition payload_cleanup drop free p (Q : iProp Σ) :=
    (∃ owner target spare, payload_words p owner target spare ∗
      WP call_ptr drop owner {{ _, WP call_ptr drop target {{ _,
      WP call_ptr drop spare {{ _, payload_words p owner target spare -∗
        WP call_ptr free p {{ _, Q }} }} }} }})%I.

  Definition payload_result drop free p (Q : iProp Σ) v :=
    (∃ status, ⌜val_to_Z v i32 = Some status⌝ ∗
      if decide (status < 0) then Q else payload_cleanup drop free p Q)%I.

  Theorem wp_payload_dealloc api finalize drop free p (Q : iProp Σ) :
    fntbl_entry api (impl_argument_payload_dealloc finalize free drop) -∗
    WP call_ptr finalize p {{ payload_result drop free p Q }} -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hapi Hcall".
    iApply (wp_single_frame (impl_argument_payload_dealloc finalize free drop)
      "self" _ _ _ eq_refl eq_refl with "Hapi").
    iIntros (a locals Ha) "Ha Htmp".
    iDestruct (big_sepL2_nil_inv_r with "Htmp") as %->.
    single_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (v) "(%status & %Hv & Hrest)".
    iApply wp_right_operand. iApply @wp_value.
    iApply (wp_int_lt _ _ _ _ 0 _ Hv); first done. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    destruct (decide (status < 0)) as [Hres|Hres].
    - rewrite (bool_decide_true (status < 0)); last done. single_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
    - rewrite (bool_decide_false (status < 0)); last done. single_jump. single_jump.
      iDestruct "Hrest" as (owner target spare) "[(#Hb & Ho & Ht & Hs) Hrest]".
      iApply (wps_payload_field _ _ "owner" _ _ _ _ _ _ Ha ltac:(by eexists)
        with "Hb Ha Ho Hrest"). iIntros "Ha Ho Hrest".
      iApply (wps_payload_field _ _ "target" _ _ _ _ _ _ Ha ltac:(by eexists)
        with "Hb Ha Ht Hrest"). iIntros "Ha Ht Hrest".
      iApply (wps_payload_field _ _ "spare" _ _ _ _ _ _ Ha ltac:(by eexists)
        with "Hb Ha Hs Hrest"). iIntros "Ha Hs Hfree".
      wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "(Hfree [$Hb $Ho $Ht $Hs])"). iIntros (ignored) "HQ".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      by iFrame.
  Qed.
End Dealloc.
