From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack Branch PointerArray VectorCount VectorArray.
From SnakeEyes.CPython Require Import RichSlotStack VectorCount VectorFields VectorCallCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition onearg_body env := impl_PyObject_CallOneArg (vc_dispatch env) (vc_get env).

Definition onearg_count :=
  (BinOp OrOp (IntOp u64) (IntOp u64)
    (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 1 i32)) vector_offset_expr).

Record onearg_frame := OneArgFrame {
  oa_func : loc;
  oa_arg : loc;
  oa_args : loc;
  oa_stack : loc;
  oa_thread : loc;
  oa_n : loc
}.

Definition oa_blocks env f :=
  subst_stmt [("func", val_of_loc (oa_func f)); ("arg", val_of_loc (oa_arg f));
    ("args", val_of_loc (oa_args f)); ("_args", val_of_loc (oa_stack f));
    ("tstate", val_of_loc (oa_thread f)); ("nargsf", val_of_loc (oa_n f))]
    <$> f_code (onearg_body env).

Definition oa_values s := s offset{void*}ₗ 1.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition oa_post f (Φ : val -> iProp Σ) v :=
    (oa_func f ↦|void*| ∗ oa_arg f ↦|void*| ∗ oa_args f ↦|void*| ∗
      oa_stack f ↦|mk_array_layout void* 2| ∗ oa_thread f ↦|void*| ∗
      oa_n f ↦|it_layout u64| ∗ Φ v)%I.

  Lemma wp_oa_frame api env p q (Φ : val -> iProp Σ) :
    fntbl_entry api (onearg_body env) -∗
    (∀ f, ⌜has_layout_loc (oa_func f) void*⌝ -∗ ⌜has_layout_loc (oa_arg f) void*⌝ -∗
      oa_func f ↦ val_of_loc p -∗ oa_arg f ↦ val_of_loc q -∗ oa_args f ↦|void*| -∗
      oa_stack f ↦|mk_array_layout void* 2| -∗ oa_thread f ↦|void*| -∗
      oa_n f ↦|it_layout u64| -∗ WPs Goto "#0" {{ oa_blocks env f, oa_post f Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params locals Hl) "Hargs Hlocals".
      inversion Hl as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst. inversion Hbx; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|args [|stack [|thread [|n [|? ?]]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iDestruct "Hlocals" as "(Hargs & Hstack & Hthread & Hn & _)".
      set f := OneArgFrame a b args stack thread n.
      iExists (oa_post f Φ). iSplitL.
      + by iApply ("Hbody" $! f with "[] [] Ha Hb Hargs Hstack Hthread Hn").
      + iIntros (v) "(Ha & Hb & Hargs & Hstack & Hthread & Hn & Hpost)". simpl. by iFrame.
  Qed.

  Lemma wp_onearg_count (Φ : val -> iProp Σ) :
    (∀ v, ⌜val_to_Z v u64 = Some (encode_count 1 true)⌝ -∗ Φ v) -∗
    WP onearg_count {{ Φ }}.
  Proof.
    iIntros "Hnext". rewrite /onearg_count. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    iApply wp_right_operand. iApply wp_vector_offset. iIntros (bit Hbit).
    iApply (wp_int_arithop _ _ _ _ 1 offset_bit (encode_count 1 true)); [done|done|done|done|].
    iIntros (v Hv). iNext. iApply "Hnext". by iPureIntro; eapply val_to_of_Z.
  Qed.

  (* The unused first word is raw storage. In particular, there is no
     premise that its bytes decode to a pointer or even to NULL. *)
  Definition oa_scratch s bytes : iProp Σ :=
    (⌜has_layout_loc s void*⌝ ∗ ⌜has_layout_val bytes void*⌝ ∗ s ↦ bytes)%I.

  Definition oa_array s bytes q : iProp Σ :=
    (oa_scratch s bytes ∗ pointer_array (oa_values s) (1/2) [q])%I.

  Lemma oa_loan s q :
    s ↦|void*| -∗ pointer_array (oa_values s) 1 [q] -∗
    ∃ bytes, oa_array s bytes q ∗ (oa_array s bytes q -∗ s ↦|mk_array_layout void* 2|).
  Proof.
    iIntros "Hs Hq". iDestruct "Hs" as (bytes Hv Hs) "Hs".
    iDestruct (loan_array _ (1/2) _ ltac:(done) with "Hq") as "[Hq Hrestore]".
    iExists bytes. iSplitL "Hs Hq"; first by rewrite /oa_array /oa_scratch; iFrame.
    iIntros "[(_ & _ & Hs) Hq]".
    iDestruct ("Hrestore" with "Hq") as "(_ & Hq & _)".
    have Hlen : length bytes = 8%nat by exact Hv.
    iExists (bytes ++ val_of_loc q)%list. iSplit.
    { iPureIntro. rewrite /has_layout_val length_app Hlen.
      have Hq : length (val_of_loc q) = 8%nat by apply val_of_loc_n_length.
      by rewrite Hq. }
    iSplit; first done. rewrite heap_mapsto_app Hlen. by iFrame.
  Qed.

  Lemma wps_oa_init blocks Φ s a b q next :
    has_layout_loc b void* ->
    s ↦|mk_array_layout void* 2| -∗ a ↦|void*| -∗ b ↦ val_of_loc q -∗
    (∀ bytes, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc (oa_values s) -∗ b ↦|void*| -∗
      oa_array s bytes q -∗ (oa_array s bytes q -∗ s ↦|mk_array_layout void* 2|) -∗
      WPs next {{ blocks, Φ }}) -∗
    WPs (Val a <-{PtrOp} (Val s) at_offset{void*, PtrOp, IntOp i32} (i2v 1 i32);
      (!{PtrOp} (Val a)) at_offset{void*, PtrOp, IntOp i32} (i2v 0 i32) <-{PtrOp}
        use{PtrOp} (Val b); next) {{ blocks, Φ }}.
  Proof.
    iIntros (Hb) "Hs Ha Hb Hnext". iDestruct (pair_uninit with "Hs") as "[Hs Hword]".
    iAssert (loc_in_bounds (oa_values s) 0) as "#Hbounds".
    { iDestruct "Hword" as (v Hv Hs) "Hword". by iApply (heap_mapsto_loc_in_bounds_0 with "Hword"). }
    wps_bind. iApply (wp_ptr_offset _ _ s _ _ 1 with "Hbounds"); [apply val_to_of_loc|done|].
    iNext. iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
    iIntros (Ha) "Ha". wps_bind.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    set ptr := val_of_loc q. wps_bind. subst ptr. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset _ _ _ _ _ 0); [apply val_to_of_loc|done|by rewrite offset_loc_0|].
    iNext. rewrite offset_loc_0.
    iApply (wps_store _ _ _ PtrOp with "Hword"); first apply val_of_loc_n_length.
    iIntros (Hword) "Hword".
    iDestruct (oa_loan s q with "Hs [Hword]") as (bytes) "[Hargs Hrestore]"; first by simpl; iFrame.
    by iApply ("Hnext" with "[] Ha Hb Hargs Hrestore").
  Qed.
End Frame.
