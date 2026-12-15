From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch VectorCount.
From SnakeEyes.CPython Require Import SequenceCheck Thread VectorCountCode VectorCount
  VectorDispatchFrame VectorExport BuiltinVectorFrame BuiltinKeywords.

Local Open Scope string_scope.

(* These are the common blocks of the generated METH_O and METH_NOARGS
   functions. Their count tests, argument expressions and arity messages
   differ in blocks 1, 3 and 8 respectively. *)
Lemma common_builtin_block env one f l :
  l ∈ ["#0"; "#2"; "#4"; "#5"; "#6"; "#7"; "#9"; "#10"; "#11"; "#12"] ->
  bf_blocks env one f !! l = bf_blocks env false f !! l.
Proof.
  rewrite !elem_of_cons elem_of_nil. intros Hl.
  repeat destruct Hl as [->|Hl]; try contradiction; destruct one; done.
Qed.

Ltac bv_jump :=
  iApply wps_goto;
    [rewrite common_builtin_block; [reflexivity|set_solver]
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Arity.
  Context `{!refinedcG Σ}.
  Variable env : builtin_vector_symbols.
  Variable one : bool.

  Lemma wps_bv_thread {W E} (runtime : W -> option E -> iProp Σ) t f p args v w Φ :
    bf_layout f ->
    thread_get runtime (bv_thread env) t -∗
    fntbl_entry (bv_keywords env) (bv_keywords_body env) -∗
    va_args (bf_base f) p args v NULL_loc -∗ bf_thread f ↦|void*| -∗ runtime w None -∗
    (va_args (bf_base f) p args v NULL_loc -∗ bf_thread f ↦ val_of_loc t -∗ runtime w None -∗
      WPs Goto "#1" {{ bf_blocks env one f, Φ }}) -∗
    WPs Goto "#0" {{ bf_blocks env one f, Φ }}.
  Proof.
    iIntros (((Hp & _ & _ & Hk) & _)) "#Hget Hfn (Hp & Ha & Hv & Hk) Ht Hw Hnext".
    bv_jump. iApply (wps_get_thread with "Hget Hw Ht"). iIntros (Ht) "Ht Hw".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iPoseProof (wp_bv_no_keywords env t p with "Hfn") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r Hr). iApply (wps_if _ _ _ _ _ _ _ _ Hr).
    bv_jump. by iApply ("Hnext" with "[$Hp $Ha $Hv $Hk] Ht Hw").
  Qed.

  Definition bv_count_test f :=
    (Val (bf_n f) <-{IntOp i64}
      Call (Val (bv_nargs env)) [@{expr} use{IntOp u64} (Val (va_count (bf_base f))) ];
     if{IntOp i32, Some "#2"}: (use{IntOp i64} (Val (bf_n f))) !={IntOp i64, IntOp i64, i32}
       (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v (bool_to_Z one) i32))
     then Goto "#6" else Goto "#10")%E.

  Lemma wps_bv_arity f v raw Φ :
    bf_layout f -> val_to_Z v u64 = Some raw ->
    fntbl_entry (bv_nargs env) impl__PyVectorcall_NARGS -∗
    va_count (bf_base f) ↦ v -∗ bf_n f ↦|it_layout i64| -∗
    (∀ n, ⌜val_to_Z n i64 = Some (nargs raw)⌝ -∗ va_count (bf_base f) ↦ v -∗ bf_n f ↦ n -∗
      WPs Goto (if bool_decide (nargs raw ≠ bool_to_Z one) then "#6" else "#10")
        {{ bf_blocks env one f, Φ }}) -∗
    WPs Goto "#1" {{ bf_blocks env one f, Φ }}.
  Proof.
    iIntros (((_ & _ & Hv & _) & _) Hraw) "Hcount Hv Hn Hnext".
    iPoseProof (wp_PyVectorcall_NARGS_inline with "Hcount") as "#Hmask".
    iApply (wps_goto _ _ _ (bv_count_test f)); first by unfold bv_count_test; destruct one.
    iNext. rewrite /bv_count_test. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Hv Hraw with "Hv"). iIntros "Hv".
    iApply (wp_wand with "(Hmask [])"); first by iPureIntro; exact Hraw.
    iIntros (n Hn).
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first exact (val_to_Z_length _ _ _ Hn).
    iIntros (Hsize) "Hn". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hsize Hn with "Hn"). iIntros "Hn".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v (bool_to_Z one) i64) (bool_to_Z one));
      [by destruct one|by destruct one|]. iNext.
    iApply (wp_int_ne _ _ _ _ (bool_to_Z one) _ Hn); first by destruct one.
    iNext. iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (nargs raw ≠ bool_to_Z one)); by iApply ("Hnext" with "[] Hv Hn").
  Qed.
End Arity.
