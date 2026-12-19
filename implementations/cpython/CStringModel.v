From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import StringBuffers Unary Stack.
From SnakeEyes.CPython Require Import ByteLoop SingleFrame IndexedFrame CStringLength.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* Byte-at-a-time library model. Read the terminator, never the
   following byte. Use a size_t index even on the longest string. *)
Definition strlen_body : function := {|
  f_args := [("s", void*)];
  f_local_vars := [("i", it_layout u64)];
  f_init := "#0";
  f_code := (
    <[ "#0" := "i" <-{IntOp u64} (i2v 0 u64); Goto "scan" ]> $
    <[ "scan" :=
      if{IntOp u8, None}: use{IntOp u8} (byte_at "s" "i")
      then Goto "next" else Goto "done" ]> $
    <[ "next" := "i" <-{IntOp u64} (use{IntOp u64} "i") +{IntOp u64,IntOp u64} (i2v 1 u64);
      Goto "scan" ]> $
    <[ "done" := Return (use{IntOp u64} "i") ]> $∅)%E
|}.

Section Model.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma strlen_fits p α bs :
    p ↦{α} terminated bs -∗ ⌜Z.of_nat (length bs) ∈ u64⌝.
  Proof.
    iIntros "Hstr". iDestruct (heap_mapsto_loc_in_bounds with "Hstr") as "#Hb".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo Hhi].
    iPureIntro. change (1 ≤ p.2) in Hlo.
    rewrite /terminated length_fmap length_app in Hhi.
    have Hmax : max_alloc_end = 18446744073709551614 by vm_compute.
    rewrite Hmax in Hhi. change (0 ≤ Z.of_nat (length bs) ≤ 18446744073709551615). lia.
  Qed.

  Lemma wp_strlen_byte a k p iv i α c Φ :
    has_layout_loc a void* -> has_layout_loc k (it_layout u64) -> val_to_Z iv u64 = Some i ->
    a ↦ val_of_loc p -∗ k ↦ iv -∗ byte_address p i ↦{α} [MByte c None] -∗
    (a ↦ val_of_loc p -∗ k ↦ iv -∗ byte_address p i ↦{α} [MByte c None] -∗
      Φ [MByte c None]) -∗
    WP (use{IntOp u8} (byte_at (Val a) (Val k)))%E {{ Φ }}.
  Proof.
    iIntros (Ha Hk Hi) "Ha Hk Hc Hnext".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hc") as "#Hb". wp_bind.
    iApply (wp_byte_at _ _ _ _ _ _ Ha Hk Hi with "Hb Ha Hk"). iIntros "Ha Hk".
    iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|by apply has_layout_loc_1|done|].
    iNext. iIntros (st) "Hc".
    have Hc : val_to_Z [MByte c None] u8 = Some (byte_val c) by done.
    rewrite (mem_cast_id_int _ _ _ Hc). by iApply ("Hnext" with "Ha Hk Hc").
  Qed.

  Lemma strlen_cons p i α c bs :
    byte_address p i ↦{α} terminated (c :: bs) ⊣⊢
      byte_address p i ↦{α} [MByte c None] ∗ byte_address p (i+1) ↦{α} terminated bs.
  Proof. by rewrite /terminated /= heap_mapsto_cons byte_address_step. Qed.

  Lemma wps_strlen_loop a k p iv i n α bs Φ :
    has_layout_loc a void* -> has_layout_loc k (it_layout u64) -> n ∈ u64 ->
    val_to_Z iv u64 = Some i -> i + Z.of_nat (length bs) = n -> byte0 ∉ bs ->
    a ↦ val_of_loc p -∗ k ↦ iv -∗ byte_address p i ↦{α} terminated bs -∗
    (∀ v, ⌜val_to_Z v u64 = Some n⌝ -∗ a ↦ val_of_loc p -∗ k ↦|it_layout u64| -∗
      byte_address p i ↦{α} terminated bs -∗ Φ v) -∗
    WPs Goto "scan" {{ single_blocks strlen_body "s" a [k], Φ }}.
  Proof.
    intros Ha Hk Hn. revert iv i.
    induction bs as [|c bs IH]; intros iv i Hi Hlen Hclean;
      iIntros "Ha Hk Hstr Hnext"; single_jump; wps_bind.
    - iApply (wp_strlen_byte _ _ _ _ _ _ byte0 _ Ha Hk Hi with "Ha Hk Hstr").
      iIntros "Ha Hk Hstr". iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      single_jump. wps_bind. iApply (wp_int_local _ _ _ _ _ Hk Hi with "Hk"). iIntros "Hk".
      iApply wps_return. iApply ("Hnext" with "[] Ha [Hk] Hstr").
      + by rewrite /= Z.add_0_r in Hlen; subst n.
      + by iApply (forget_int _ _ _ _ Hk Hi with "Hk").
    - apply not_elem_of_cons in Hclean as [Hnz Hclean].
      have Hnonzero : byte_val c ≠ 0 by intros H; apply Hnz; apply byte_eq; by rewrite H.
      iEval (rewrite strlen_cons) in "Hstr". iDestruct "Hstr" as "[Hc Hstr]".
      iApply (wp_strlen_byte _ _ _ _ _ _ c _ Ha Hk Hi with "Ha Hk Hc").
      iIntros "Ha Hk Hc". iApply (wps_if _ _ _ _ _ _ _ (byte_val c)); first done.
      rewrite bool_decide_true; last done. single_jump.
      have Hstep : i+1 ∈ u64.
      { rewrite length_cons in Hlen. have Hr := val_to_Z_in_range _ _ _ Hi.
        destruct Hr, Hn. split; lia. }
      iApply (wps_copy_increment _ _ _ _ _ _ Hk Hi Hstep with "Hk"). iIntros (v Hv) "Hk".
      iApply (IH v (i+1) Hv ltac:(rewrite length_cons in Hlen; lia) Hclean with "Ha Hk Hstr").
      iIntros (r Hr) "Ha Hk Hstr". iApply ("Hnext" with "[] Ha Hk [Hc Hstr]"); first done.
      rewrite strlen_cons. by iFrame.
  Qed.

  Theorem wp_strlen api : fntbl_entry api strlen_body -∗ strlen_bytes api.
  Proof.
    iIntros "#Hfn !>" (p α bs Hbs) "Hstr". destruct Hbs as [_ Hclean].
    iDestruct (strlen_fits with "Hstr") as %Hn.
    iApply (wp_single_frame _ "s" with "Hfn"); [done|done|].
    iIntros (a ls Ha) "Ha Hlocals". iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct ls as [|k [|? ?]]; try discriminate. iDestruct "Hlocals" as "[Hk _]".
    single_jump. iApply (wps_store _ _ _ (IntOp u64) with "Hk"); first done. iIntros (Hk) "Hk".
    iApply (wps_strlen_loop a k p (i2v 0 u64) 0 _ α bs _ Ha Hk Hn ltac:(done) ltac:(lia) Hclean
      with "Ha Hk [Hstr]"); first by rewrite /byte_address offset_loc_0.
    iIntros (v Hv) "Ha Hk Hstr". rewrite /single_post /indexed_locals /= /byte_address offset_loc_0.
    iFrame "Hk Hstr". iSplitL "Ha"; first by iApply forget_pointer. done.
  Qed.
End Model.
