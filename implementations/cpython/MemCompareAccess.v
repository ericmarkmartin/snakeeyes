From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch.
From SnakeEyes.CPython Require Import ByteLoop TruthOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* A common library model for unsigned bytes and signed wchar_t.
   Compare values after promotion to int and stop at a mismatch. *)
Definition cmp_address it p i := p offset{it_layout it}ₗ i.
Definition cmp_element it (p i : expr) :=
  UnOp (CastOp (IntOp i32)) (IntOp it)
    (use{IntOp it} ((use{PtrOp} p) at_offset{it_layout it,PtrOp,IntOp u64} (use{IntOp u64} i)))%E.
Definition cmp_less it (p q i : expr) yes no :=
  (if{IntOp i32, None}: cmp_element it p i <{IntOp i32,IntOp i32,i32} cmp_element it q i
    then Goto yes else Goto no)%E.

Definition cmp_body it : function := {|
  f_args := [("a", void*); ("b", void*); ("n", it_layout u64)];
  f_local_vars := [("i", it_layout u64)];
  f_init := "init";
  f_code := (
    <[ "init" := "i" <-{IntOp u64} (i2v 0 u64); Goto "check" ]> $
    <[ "check" :=
      if{IntOp i32, None}: (use{IntOp u64} "i") <{IntOp u64,IntOp u64,i32} (use{IntOp u64} "n")
      then Goto "left" else Goto "equal" ]> $
    <[ "left" := cmp_less it "a" "b" "i" "less" "right" ]> $
    <[ "right" := cmp_less it "b" "a" "i" "more" "next" ]> $
    <[ "next" := "i" <-{IntOp u64} (use{IntOp u64} "i") +{IntOp u64,IntOp u64} (i2v 1 u64);
      Goto "check" ]> $
    <[ "less" := Return (i2v (-1) i32) ]> $
    <[ "more" := Return (i2v 1 i32) ]> $
    <[ "equal" := Return (i2v 0 i32) ]> $∅)%E
|}.

Definition cmp_unit_blocks it (a b l k : loc) :=
  subst_stmt [("a", val_of_loc a); ("b", val_of_loc b);
    ("n", val_of_loc l); ("i", val_of_loc k)] <$> f_code (cmp_body it).

Section Words.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_cmp_element it a k p iv i α raw x Φ :
    has_layout_loc a void* -> has_layout_loc k (it_layout u64) -> val_to_Z iv u64 = Some i ->
    has_layout_loc p (it_layout it) -> val_to_Z raw it = Some x -> x ∈ i32 ->
    a ↦ val_of_loc p -∗ k ↦ iv -∗ cmp_address it p i ↦{α} raw -∗
    (∀ v, ⌜val_to_Z v i32 = Some x⌝ -∗
       a ↦ val_of_loc p -∗ k ↦ iv -∗ cmp_address it p i ↦{α} raw -∗ Φ v) -∗
    WP cmp_element it (Val a) (Val k) {{ Φ }}.
  Proof.
    iIntros (Ha Hk Hi Hp Hx Hfit) "Ha Hk Hx Hnext".
    have Hloc : has_layout_loc (cmp_address it p i) (it_layout it).
    { apply has_layout_loc_offset_loc; last done. unfold layout_wf. apply Z.divide_refl. }
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hx") as "#Hb".
    rewrite /cmp_element. iApply wp_operand. wp_bind. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hk Hi with "Hk"). iIntros "Hk".
    wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    wp_bind. iApply (wp_ptr_offset with "Hb"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_deref with "Hx");
      [by right|apply val_to_of_loc|exact Hloc|exact (val_to_Z_length _ _ _ Hx)|].
    iNext. iIntros (st) "Hx".
    rewrite (mem_cast_id_int _ _ _ Hx). iApply (wp_integer_cast _ _ _ _ _ Hx Hfit).
    iIntros (v Hv). by iApply ("Hnext" with "[] Ha Hk Hx").
  Qed.

  Lemma wps_cmp_less it a b k p q iv i α β u v x y yes no Q Φ :
    has_layout_loc a void* -> has_layout_loc b void* ->
    has_layout_loc k (it_layout u64) -> val_to_Z iv u64 = Some i ->
    has_layout_loc p (it_layout it) -> has_layout_loc q (it_layout it) ->
    val_to_Z u it = Some x -> x ∈ i32 -> val_to_Z v it = Some y -> y ∈ i32 ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ k ↦ iv -∗
    cmp_address it p i ↦{α} u -∗ cmp_address it q i ↦{β} v -∗
    (a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ k ↦ iv -∗
     cmp_address it p i ↦{α} u -∗ cmp_address it q i ↦{β} v -∗
     WPs Goto (if x <? y then yes else no) {{ Q, Φ }}) -∗
    WPs cmp_less it (Val a) (Val b) (Val k) yes no {{ Q, Φ }}.
  Proof.
    iIntros (Ha Hb Hk Hi Hp Hq Hu Hx Hv Hy) "Ha Hb Hk Hx Hy Hnext". rewrite /cmp_less.
    wps_bind. iApply wp_left_operand.
    iApply (wp_cmp_element _ _ _ _ _ _ _ _ _ _ Ha Hk Hi Hp Hu Hx with "Ha Hk Hx").
    iIntros (z Hz) "Ha Hk Hx". iApply wp_right_operand.
    iApply (wp_cmp_element _ _ _ _ _ _ _ _ _ _ Hb Hk Hi Hq Hv Hy with "Hb Hk Hy").
    iIntros (w Hw) "Hb Hk Hy". iApply (wp_int_lt _ _ _ _ _ _ Hz Hw). iNext.
    destruct (Z.ltb_spec x y).
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply ("Hnext" with "Ha Hb Hk Hx Hy").
    - rewrite bool_decide_false; last lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply ("Hnext" with "Ha Hb Hk Hx Hy").
  Qed.
End Words.
