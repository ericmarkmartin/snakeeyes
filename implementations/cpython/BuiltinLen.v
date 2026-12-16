From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length Integral Boxing.
From SnakeEyes.Iris Require Import Contract Methods Adoption Capture Boxing.
From SnakeEyes.CAPI Require Import Unary Binary Stack StackPair Branch IntBranch
  Binding Size Reference ObjectCall Integral.
From SnakeEyes.CPython Require Import BuiltinLenCode.

Local Open Scope string_scope.

Section Body.
  Context `{!refinedcG Σ}.

  (* Forward exactly the bytes returned by PyObject_Size on success.
     A negative result goes straight to NULL with no call to the
     constructor and no change to the pending exception. *)
  Lemma wp_builtin_len_calls {E : Type} fn size make self p (Φ : val -> iProp Σ) :
    fntbl_entry fn (impl_builtin_len make size) -∗
    WP call_ptr size p {{ v, ∃ out : api_result (length_value (max_int ssize_t)) E,
      ⌜size_encoding v out⌝ ∗
      match out with
      | Returned _ => WP construct_call make v {{ Φ }}
      | Raised _ => Φ (val_of_loc NULL_loc)
      end }} -∗
    WP call_pair fn self p {{ Φ }}.
  Proof.
    iIntros "Hfn Hcalls".
    iApply (wp_pair_local (it_layout ssize_t) "module" "obj" "res" with "Hfn"); try done.
    iIntros (a b r Ha Hb) "Ha Hb Hr".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply (wp_wand with "Hcalls"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "H". unfold size_encoding in Hv.
    iApply (wps_store _ _ _ (IntOp ssize_t) with "Hr"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hr) "Hr". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hr Hv with "Hr"). iIntros "Hr".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 ssize_t) 0); [done|done|]. iNext.
    iApply (wp_int_lt _ _ _ _ 0); [exact Hv|done|]. iNext.
    iApply wps_if; first apply i2v_bool_Some. destruct out as [n|e]; simpl.
    - have Hn : ¬ (length_Z n < 0)%Z by apply Z.nlt_ge, length_nonnegative.
      rewrite (bool_decide_false _ Hn). simpl.
      do 2 (iApply wps_goto; [done|iNext; rewrite /subst_stmt /subst_l /subst /=]).
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Hr Hv with "Hr"). iIntros "Hr".
      iApply (wp_wand with "H"). iIntros (result) "H". iApply wps_return.
      iFrame "Ha Hb H". by iApply (forget_int _ _ _ _ Hr Hv with "Hr").
    - iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=. iApply wps_return.
      iFrame "Ha Hb H". by iApply (forget_int _ _ _ _ Hr Hv with "Hr").
  Qed.
End Body.

Section Interface.
  Context `{!refinedcG Σ} {W Id E Slot : Type}.
  Variable ints : integral_model W Id E.
  Variable lookup : W -> Id -> option Slot.
  Variable missing : Id -> W -> E -> W -> Prop.
  Variable method : Slot -> Id -> effect W (length_value (max_int ssize_t)) E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation measure := (length_call (max_int ssize_t) lookup missing method).
  Local Notation action := (boxed_size ints measure).

  Theorem wp_builtin_len fn size make self p obj w :
    fntbl_entry fn (impl_builtin_len make size) -∗
    size_spec lookup missing method runtime receiver size -∗
    construct_spec ints runtime owned FromSsize make -∗
    receiver p obj -∗ runtime w None -∗
    WP call_pair fn self p {{ v, receiver p obj ∗ object_post runtime owned (action obj w) v }}.
  Proof.
    iIntros "#Hfn Hsize #Hmake Hp Hw". iEval (rewrite size_spec_equiv) in "Hsize".
    iApply (wp_builtin_len_calls (E:=E) with "Hfn").
    iApply (wp_wand with "(Hsize Hp Hw)"). iIntros (v) "H".
    iDestruct "H" as (out Hv mid Hsize) "[Hp Hw]". iExists out. iSplit; first done.
    destruct out as [n|e].
    - iPoseProof ("Hmake" $! v (length_Z n) mid with "[//] Hw") as "H".
      iApply (wp_wand with "H"). iIntros (r) "H".
      iDestruct "H" as (result after Hmade) "Href".
      iFrame "Hp". iExists result, after. iFrame. iPureIntro.
      exists (Returned n), mid. by split.
    - iFrame "Hp". iExists (Raised e), mid. iSplit.
      + iPureIntro. apply boxed_size_raised. by left.
      + iFrame. iPureIntro. apply val_to_of_loc.
  Qed.

  (* The same language-independent specification as a composition of
     independently verified scalar and constructor bindings. *)
  Theorem builtin_len_spec fn size make self :
    fntbl_entry fn (impl_builtin_len make size) -∗
    size_spec lookup missing method runtime receiver size -∗
    construct_spec ints runtime owned FromSsize make -∗
    boxed_size_spec ints runtime (held pointer_value owned) receiver measure
      (capture runtime pointer_value owned (projected_binding (call_pair fn self) id)).
  Proof.
    iIntros "#Hfn #Hs #Hi !>" (p obj w) "Hp Hw".
    iApply run_capture. rewrite -object_resources_equiv.
    by iApply (wp_builtin_len with "Hfn Hs Hi Hp Hw").
  Qed.
End Interface.

From SnakeEyes.CPython Require Import SizeDispatch Size.

Section Dispatcher.
  Context `{!refinedcG Σ} {W Id E Slot : Type}.
  Variable ints : integral_model W Id E.
  Variable slots : suite -> W -> Id -> option Slot.
  Variable code : Slot -> addr.
  Variable fail : diagnostic -> Id -> W -> E -> W -> Prop.
  Variable method : Slot -> Id -> effect W (length_value (max_int ssize_t)) E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.

  Theorem wp_linked_builtin_len fn size make self env :
    fntbl_entry fn (impl_builtin_len make size) -∗
    dependencies slots code fail method runtime receiver env -∗
    exports ObjectSize false env size size -∗
    construct_spec ints runtime owned FromSsize make -∗
    boxed_size_spec ints runtime (held pointer_value owned) receiver
      (length_call (max_int ssize_t) (Size.lookup slots ObjectSize)
        (Size.missing slots fail ObjectSize) method)
      (capture runtime pointer_value owned (projected_binding (call_pair fn self) id)).
  Proof.
    iIntros "Hfn Hdeps Hexports Hmake".
    iApply (builtin_len_spec with "Hfn [Hdeps Hexports] Hmake").
    by iApply (wp_size_export with "Hdeps Hexports").
  Qed.
End Dispatcher.
