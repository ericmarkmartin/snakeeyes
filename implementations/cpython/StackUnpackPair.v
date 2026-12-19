From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch Ssize PointerArray.
From SnakeEyes.CPython Require Import Fields ReserveCells TupleSlots TupleArrayFrame
  TuplePutCode TuplePut StackUnpackFrame StackUnpackPos.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition su_take_expr e a :=
  (Call (Val (su_retain e)) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a)) ])%E.

Definition su_key_expr e f :=
  (Call (Val (su_set e)) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val (su_names f)));
    use{IntOp i64} (Val (su_i f)); UnOp (CastOp PtrOp) PtrOp (su_take_expr e (su_key f)) ])%E.

Section Pair.
  Context `{!refinedcG Σ}.

  Lemma wp_su_take e a p (R : iProp Σ) :
    pointer_word a p -∗ WP call_ptr (su_retain e) p {{ v, ⌜v = val_of_loc p⌝ ∗ R }} -∗
    WP su_take_expr e a {{ v, ⌜v = val_of_loc p⌝ ∗ a ↦|void*| ∗ R }}.
  Proof.
    iIntros "[%Ha Ha] Hretain". iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ p Ha) as "#Hp". iPoseProof (read_cast with "Hp") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_wand with "Hretain"). iIntros (v) "[-> HR]". by iFrame.
  Qed.

  (* A private tuple takes the key before the value is retained.
     Each slot is written once, with no read of its old contents. *)
  Lemma wps_su_key Q Φ e f names key n keys (R : iProp Σ) s :
    (length keys < n)%nat ->
    fntbl_entry (su_set e) impl_PyTuple_SET_ITEM -∗ loc_in_bounds names (ly_size struct_tupleobject) -∗
    pointer_word (su_names f) names -∗ number (su_i f) (length keys) -∗
    pointer_word (su_key f) key -∗ inline_prefix (tuple_start names) n keys -∗
    WP call_ptr (su_retain e) key {{ v, ⌜v = val_of_loc key⌝ ∗ R }} -∗
    (pointer_word (su_names f) names -∗ number (su_i f) (length keys) -∗
      su_key f ↦|void*| -∗ inline_prefix (tuple_start names) n (keys ++ [key]) -∗
      R -∗ WPs s {{ Q, Φ }}) -∗
    WPs (expr: su_key_expr e f; s) {{ Q, Φ }}.
  Proof.
    iIntros (Hlt) "Hfn #Hb [%Ha Ha] Hi Hkey Hkeys Htake Hnext".
    iDestruct "Hi" as (iv [Hi Hiv]) "Hi".
    rewrite /su_key_expr. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ names Ha) as "#Ha'". iPoseProof (read_cast with "Ha'") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hi Hiv with "Hi"). iIntros "Hi". iApply wp_operand.
    iPoseProof (wp_su_take with "Hkey Htake") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(-> & Hkey & HR)".
    iApply (wp_cast_loc _ _ key); first apply val_to_of_loc. iNext.
    iPoseProof (wp_tuple_fill _ _ _ n _ key Hiv Hlt with "Hfn Hb Hkeys") as "Hset".
    iApply (wp_wand with "Hset"). iIntros (ret) "Hkeys".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply ("Hnext" with "[$Ha] [Hi] Hkey Hkeys HR"); first done. iExists iv. by iFrame.
  Qed.

  Lemma wps_su_value Q Φ e f array value n values (R : iProp Σ) s :
    (length values < n)%nat ->
    pointer_word (su_kwstack f) array -∗ number (su_i f) (length values) -∗
    pointer_word (su_value f) value -∗ inline_prefix array n values -∗
    WP call_ptr (su_retain e) value {{ v, ⌜v = val_of_loc value⌝ ∗ R }} -∗
    (pointer_word (su_kwstack f) array -∗ number (su_i f) (length values) -∗
      su_value f ↦|void*| -∗ inline_prefix array n (values ++ [value]) -∗
      R -∗ WPs s {{ Q, Φ }}) -∗
    WPs ((!{PtrOp} (Val (su_kwstack f))) at_offset{void*, PtrOp, IntOp i64}
       (use{IntOp i64} (Val (su_i f))) <-{PtrOp} su_take_expr e (su_value f); s) {{ Q, Φ }}.
  Proof.
    iIntros (Hlt) "Ha Hi Hvalue Hvalues Htake Hnext". wps_bind.
    iPoseProof (wp_su_take with "Hvalue Htake") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(-> & Hvalue & HR)".
    iApply (wps_su_fill _ _ _ _ _ _ _ value _ Hlt with "Ha Hi Hvalues").
    iIntros "Ha Hi Hvalues". by iApply ("Hnext" with "Ha Hi Hvalue Hvalues HR").
  Qed.
End Pair.
