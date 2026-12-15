From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Methods Calls VectorArguments VectorCall.
From SnakeEyes.Iris Require Import Contract Effects VectorCall.
From SnakeEyes.CAPI Require Import Binary Ternary Forward Branch Stack Reference Binding ObjectCall
  PointerArray VectorCount VectorArray VectorCall.
From SnakeEyes.Examples.VectorCall Require Import Code.
Local Open Scope string_scope.

Definition method_flag :=
  ((UnOp (CastOp $ IntOp size_t) (IntOp i32) (i2v 1 i32)) |{IntOp size_t, IntOp size_t}
    ((UnOp (CastOp $ IntOp size_t) (IntOp i32) (i2v 1 i32)) <<{IntOp size_t, IntOp size_t}
     (((UnOp (CastOp $ IntOp size_t) (IntOp i32) (i2v 8 i32)) ×{IntOp size_t, IntOp size_t}
       (i2v (it_layout size_t).(ly_size) size_t)) -{IntOp size_t, IntOp size_t}
       (UnOp (CastOp $ IntOp size_t) (IntOp i32) (i2v 1 i32)))))%E.

Section Flags.
  Context `{!refinedcG Σ}.

  Lemma wp_nargs client api :
    fntbl_entry client (impl_client_nargs api) -∗ nargs_api api -∗ nargs_api client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v raw Hv).
    iApply (wp_forward [("nargsf", IntOp size_t)] client api [v] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" $! v raw with "[//]").
  Qed.

  Corollary wp_nargs_split {Id} client api v saved (a : vector_args Id) :
    encoded_count v (positional_count a) saved ->
    fntbl_entry client (impl_client_nargs api) -∗ nargs_api api -∗
    WP Call (Val client) [Val v] {{ r, ∃ n,
      ⌜val_to_Z r ssize_t = Some (Z.of_nat n) ∧
        decode_vector n (vector_values a) (vector_keys a) = Some a⌝ }}.
  Proof.
    iIntros (Hv) "Hfn Hapi". iPoseProof (wp_nargs with "Hfn Hapi") as "H".
    by iApply (wp_count_split client v saved a Hv with "H").
  Qed.

  (* Evaluate the actual PY_VECTORCALL_ARGUMENTS_OFFSET macro. *)
  Lemma wp_flag (Φ : val -> iProp Σ) :
    (∀ v, ⌜val_to_Z v size_t = Some (encode_count 1 true)⌝ -∗ Φ v) -∗
    WP method_flag {{ Φ }}.
  Proof.
    iIntros "HΦ". rewrite /method_flag. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v 1 size_t) 1); [done|done|]. iNext.
    iApply wp_right_operand. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v 1 size_t) 1); [done|done|]. iNext.
    iApply wp_right_operand. iApply wp_left_operand. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v 8 size_t) 8); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ 8 8 64); [done|done|done|done|].
    iIntros (size Hsize). iNext. iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1 size_t) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ 64 1 63); [by eapply val_to_of_Z|done|done|done|].
    iIntros (shift Hshift). iNext.
    iApply (wp_int_arithop _ _ _ _ 1 63 offset_bit);
      [done|by eapply val_to_of_Z|done|repeat split; done|].
    iIntros (bit Hbit). iNext.
    iApply (wp_int_arithop _ _ _ _ 1 offset_bit (encode_count 1 true));
      [done|by eapply val_to_of_Z|done|done|].
    iIntros (v Hv). iNext. iApply "HΦ". iPureIntro. by eapply val_to_of_Z.
  Qed.
End Flags.

Section Calls.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Local Notation api := (vector_api m runtime receiver owned address).
  Local Notation packed := (packed_api m runtime receiver owned).

  Definition wrapper kind :=
    match kind with FunctionEntry => impl_client_direct | MethodEntry => impl_client_method end.
  Definition params :=
    [("target", PtrOp); ("array", PtrOp); ("nargsf", IntOp size_t); ("names", PtrOp)].

  Lemma wp_vector kind client fn :
    fntbl_entry client (wrapper kind fn) -∗ api kind fn -∗ api kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p fr f names a w Hready) "Hf Hargs Hw".
    iDestruct "Hargs" as "(%Hcounts & Hrest)".
    iPoseProof ("Hapi" $! p fr f names a w with "[//] Hf [Hrest] Hw") as "Hcall"; first by iFrame.
    destruct Hcounts as [[_ Hn] _]. destruct kind;
      (iApply (wp_forward params client fn [val_of_loc p;val_of_loc (values_pointer fr);
        nargsf fr;val_of_loc (names_pointer fr)] with "Hfn Hcall");
       [unfold params; check_forwarder|unfold params; check_arguments]).
  Qed.

  Lemma wp_packed client fn :
    fntbl_entry client (impl_client_packed fn) -∗ packed fn -∗ packed client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q r f args kwargs w Hvector Htuple Hdict) "Hf Ha Hk Hw".
    iPoseProof ("Hapi" $! p q r f args kwargs w with "[//] [//] [//] Hf Ha Hk Hw") as "H".
    iApply (wp_forward [("receiver", PtrOp); ("args", PtrOp); ("keywords", PtrOp)]
      client fn [val_of_loc p;val_of_loc q;val_of_loc r] with "Hfn H");
      [check_forwarder|check_arguments].
  Qed.

  Definition flag kind := match kind with FunctionEntry => false | MethodEntry => true end.
  Local Notation arg := (λ x, live_argument receiver (address x) (Some x)).

  (* The local that receives the value parameter is the entire array.
     The method case grants its address to the callee as scratch. *)
  Lemma wp_single_call kind fn h b v f x w :
    has_layout_loc b void* -> val_to_Z v size_t = Some (encode_count 1 (flag kind)) ->
    ready m kind w f None (VectorArgs [x] []) ->
    api kind fn -∗ b ↦ val_of_loc (address x) -∗
    receiver h f -∗ arg x -∗ runtime w None -∗
    WP Call (Val fn) [Val h; Val b; Val v; Val NULL_loc] {{ r,
      b ↦|void*| ∗ receiver h f ∗ arg x ∗ object_post runtime owned
        (perform m kind f (VectorArgs [x] []) w) r }}.
  Proof.
    iIntros (Hb Hv Hready) "#Hapi Hb Hf Hx Hw".
    set (fr := VectorFrame b v NULL_loc 1 (if flag kind then Some (address x) else None)).
    iPoseProof ("Hapi" $! h fr f None (VectorArgs [x] []) w with "[//] Hf [Hb Hx] Hw") as "Hcall".
    { rewrite /arguments /fr /framed_count. iSplit.
      { iPureIntro. destruct kind; repeat split; try done. }
      iSplit; first done. iSplitL "Hx"; first by rewrite /= right_id.
      destruct kind; simpl; by iFrame. }
    iApply (wp_wand with "Hcall"). iIntros (r) "H".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after Hstep) "[[Hf Hargs] Hw]".
    iDestruct "Hargs" as "(_ & _ & Hrefs & Hcells)".
    iEval (rewrite /vector_values /= right_id) in "Hrefs". iFrame "Hf Hrefs".
    iSplitL "Hcells".
    { iApply (forget_pointer b (address x) Hb).
      destruct kind; simpl; [iDestruct "Hcells" as "(_ & $ & _)"|
        iDestruct "Hcells" as "(_ & (_ & $ & _) & _)"]. }
    iExists out,after. iSplit; first done. destruct out; by iFrame.
  Qed.

  Theorem wp_one client fn h f x w :
    live (heap_of m w) x ->
    fntbl_entry client (impl_client_one fn) -∗ api FunctionEntry fn -∗
    receiver h f -∗ arg x -∗ runtime w None -∗
    WP call_pair client h (address x) {{ r,
      receiver h f ∗ arg x ∗ object_post runtime owned (direct m f (VectorArgs [x] []) w) r }}.
  Proof.
    iIntros (Hlive) "Hfn Hapi Hf Hx Hw".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /AddrOf /LValue /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply @wp_value.
    iApply (wp_cast_int _ _ (i2v 1 size_t) 1); [done|done|]. iNext. iApply @wp_value.
    iPoseProof (wp_single_call FunctionEntry fn h b (i2v 1 size_t) f x w Hb eq_refl
      (single_ready m w f x Hlive) with "Hapi Hb Hf Hx Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "H".
    iApply wps_return. iFrame "H". iApply (forget_pointer with "Ha"). done.
  Qed.

  Theorem wp_method_zero client fn h name x w :
    is_text (calls m) w name -> live (heap_of m w) x ->
    fntbl_entry client (impl_client_method_zero fn) -∗ api MethodEntry fn -∗
    receiver h name -∗ arg x -∗ runtime w None -∗
    WP call_pair client h (address x) {{ r,
      receiver h name ∗ arg x ∗ object_post runtime owned (method m name x (VectorArgs [] []) w) r }}.
  Proof.
    iIntros (Hname Hlive) "Hfn Hapi Hname Hx Hw".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /AddrOf /LValue /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply @wp_value.
    iApply wp_flag. iIntros (v Hv). iApply @wp_value.
    iPoseProof (wp_single_call MethodEntry fn h b v name x w Hb Hv
      (zero_method_ready m w name x Hname Hlive) with "Hapi Hb Hname Hx Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "H".
    iApply wps_return. iFrame "H". iApply (forget_pointer with "Ha"). done.
  Qed.
End Calls.
