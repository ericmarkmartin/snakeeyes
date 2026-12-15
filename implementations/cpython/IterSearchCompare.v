From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Search IterSearch Calls.
From SnakeEyes.CAPI Require Import Unary Stack Branch Calls Status.
From SnakeEyes.CPython Require Import TruthOps ReferenceTemps IterSearchFrame IterSearchAdvance
  IterSearchCalls.

Local Open Scope string_scope.

Definition scan_cmp_branch f :=
  IfS (IntOp i32) (Some "#10")
    (BinOp (LtOp i32) (IntOp i32) (IntOp i32)
      (use{IntOp i32} (Val (sc_cmp f)))%E (Val (i2v 0 i32))) (Goto "#33") (Goto "#34").

Lemma scan_compared {W O S E} (protocol : search_protocol W O S E) key item w out mid after :
  compare_bool (search_comparison protocol) Equal item key w out mid ->
  release_item protocol item (pending out) mid after ->
  compare_item protocol key (Some item) w (scan_comparison out) after.
Proof.
  intros Hcmp Hrelease. exists mid. split; last by destruct out.
  exists out, mid. by destruct out.
Qed.

Section Compare.
  Context `{!refinedcG Σ} {W O S E : Type}.

  Lemma wps_cmp_positive env mode f v b Φ :
    has_layout_loc (sc_cmp f) (it_layout i32) -> val_to_Z v i32 = Some (bool_code b) ->
    sc_cmp f ↦ v -∗
    (sc_cmp f ↦|it_layout i32| -∗ WPs Goto (scan_branch (Some b)) {{scan_blocks env mode f, Φ}}) -∗
    WPs Goto "#34" {{scan_blocks env mode f, Φ}}.
  Proof.
    iIntros (Hc Hv) "Hc Hnext". scan_jump mode. scan_jump mode.
    wps_bind. iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Hc Hv with "Hc").
    iIntros "Hc". iApply (wp_order _ _ _ (bool_code b) 0 true); [done|done|]. iNext.
    iPoseProof (forget_int _ _ _ _ Hc Hv with "Hc") as "Hc".
    destruct b.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply "Hnext".
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. scan_jump mode. by iApply "Hnext".
  Qed.

  Lemma wps_cmp_branch env mode f v (out : api_result bool E) Φ :
    has_layout_loc (sc_cmp f) (it_layout i32) ->
    val_to_Z v i32 = Some (encode_result bool_code (-1) out).1 ->
    sc_cmp f ↦ v -∗
    (sc_cmp f ↦|it_layout i32| -∗
      WPs Goto (scan_step_label (scan_comparison out)) {{scan_blocks env mode f, Φ}}) -∗
    WPs scan_cmp_branch f {{scan_blocks env mode f, Φ}}.
  Proof.
    iIntros (Hc Hv) "Hc Hnext". rewrite /scan_cmp_branch. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
    iApply (wp_order _ _ _ _ 0 false _ Hv); first done. iNext.
    destruct out as [b|e].
    - iApply (wps_if _ _ _ _ _ _ _ 0); first by destruct b.
      by iApply (wps_cmp_positive _ _ _ _ b _ Hc Hv with "Hc Hnext").
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. scan_jump mode.
      iApply "Hnext". by iApply (forget_int _ _ _ _ Hc Hv with "Hc").
  Qed.

  Variable protocol : search_protocol W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable env : scan_symbols.

  (* Comparison borrows the item, then releases it before testing cmp.
     This order matters if the comparison raises or the item finalizes. *)
  Lemma wps_scan_compare mode f r item q key w Φ :
    scan_layout f ->
    scan_compare_calls protocol runtime receiver owned env -∗
    owned r item -∗ receiver q key -∗ runtime w None -∗
    sc_item f ↦ val_of_loc r -∗ sc_obj f ↦ val_of_loc q -∗ sc_cmp f ↦|it_layout i32| -∗
    (∀ out after, ⌜compare_item protocol key (Some item) w out after⌝ -∗
      receiver q key -∗ runtime after (pending out) -∗
      sc_item f ↦|void*| -∗ sc_obj f ↦ val_of_loc q -∗ sc_cmp f ↦|it_layout i32| -∗
      WPs Goto (scan_step_label out) {{scan_blocks env mode f, Φ}}) -∗
    WPs Goto "#9" {{scan_blocks env mode f, Φ}}.
  Proof.
    iIntros ((_ & Hb & _ & Ha & _ & _ & _ & Hc)) "(#Hborrow & #Hcmp & #Hdrop)
      Hr Hq Hw Ha Hb Hc Hnext".
    scan_jump mode. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb". iApply @wp_value.
    iDestruct ("Hborrow" with "Hr") as "[Hitem Hrestore]".
    iPoseProof ("Hcmp" $! r q (i2v 2 i32) item key Equal w with "[] Hitem Hq Hw") as "Hcall";
      first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hitem & Hq & Hout)".
    iDestruct ("Hrestore" with "Hitem") as "Hr".
    iDestruct "Hout" as (out mid Hcmp) "Hstatus".
    iAssert (⌜val_to_Z v i32 = Some (encode_result bool_code (-1) out).1⌝ ∗
        runtime mid (pending out))%I with "[Hstatus]" as "[%Hv Hw]".
    { by destruct out. }
    iApply (wps_store _ _ _ (IntOp i32) with "Hc"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (_) "Hc".
    iApply (wps_release_local _ _ _ _ _ _ _ Ha with "Ha (Hdrop Hr Hw)").
    iIntros "Ha Hafter". iDestruct "Hafter" as (after Hrelease) "Hw".
    iApply (wps_cmp_branch _ _ _ _ out _ Hc Hv with "Hc"). iIntros "Hc".
    have Hrun := scan_compared _ _ _ _ _ _ _ Hcmp Hrelease.
    iApply ("Hnext" $! (scan_comparison out) after with "[] Hq [Hw] Ha Hb Hc");
      first done. by destruct out.
  Qed.
End Compare.
