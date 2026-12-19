From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Stack Branch Ssize.
From SnakeEyes.CPython Require Import IndexedFrame StackFreeCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record sf_symbols := StackFreeSymbols {
  sf_size : loc; sf_dec : loc; sf_tail : loc; sf_mem : loc
}.

Definition sf_body e :=
  impl__PyStack_UnpackDict_Free (sf_size e) (sf_dec e) (sf_tail e).
Definition sf_last e :=
  impl__PyStack_UnpackDict_FreeNoDecRef (sf_mem e) (sf_dec e).

Record sf_frame := StackFreeFrame {
  sf_stack : loc; sf_nargs : loc; sf_names : loc; sf_i : loc; sf_n : loc
}.

Definition sf_blocks e f :=
  subst_stmt [("stack", val_of_loc (sf_stack f)); ("nargs", val_of_loc (sf_nargs f));
    ("kwnames", val_of_loc (sf_names f)); ("i", val_of_loc (sf_i f));
    ("n", val_of_loc (sf_n f))] <$> f_code (sf_body e).

Ltac sf_jump :=
  iApply wps_goto; [rewrite /sf_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition sf_post f (R : iProp Σ) (_ : val) :=
    (sf_stack f ↦|void*| ∗ sf_nargs f ↦|it_layout i64| ∗ sf_names f ↦|void*| ∗
      sf_i f ↦|it_layout i64| ∗ sf_n f ↦|it_layout i64| ∗ R)%I.

  Lemma wp_sf_frame e api array v names n R :
    val_to_Z v i64 = Some n -> fntbl_entry api (sf_body e) -∗
    (∀ f, ⌜has_layout_loc (sf_stack f) void*⌝ -∗ ⌜has_layout_loc (sf_names f) void*⌝ -∗
      sf_stack f ↦ val_of_loc array -∗ number (sf_nargs f) n -∗
      sf_names f ↦ val_of_loc names -∗ sf_i f ↦|it_layout i64| -∗ sf_n f ↦|it_layout i64| -∗
      WPs Goto "#0" {{ sf_blocks e f, sf_post f R }}) -∗
    WP call_three api array v names {{ _, R }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc array; v; val_of_loc names] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hv).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|i [|k [|? ?]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? more ? Hc Hmore]; subst. inversion Hmore; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iDestruct "Hlocals" as "(Hi & Hk & _)".
      set f := StackFreeFrame a b c i k.
      iExists (sf_post f R). iSplitL.
      + iApply ("Hbody" $! f with "[] [] Ha [Hb] Hc Hi Hk"); try done.
        iExists v. by iFrame.
      + iIntros (r) "(Ha & Hb & Hc & Hi & Hk & HR)". by iFrame.
  Qed.

  (* Even the NoDecRef variant releases kwnames. The skipped
     decrements are the argument elements, never the tuple. *)
  Lemma wp__PyStack_UnpackDict_FreeNoDecRef e array names (R : iProp Σ) :
    fntbl_entry (sf_tail e) (sf_last e) -∗
    loc_in_bounds (array offset{void*}ₗ (-1)) 0 -∗
    WP call_ptr (sf_mem e) (array offset{void*}ₗ (-1)) {{ _,
      WP call_ptr (sf_dec e) names {{ _, R }} }} -∗
    WP call_pair (sf_tail e) array names {{ _, R }}.
  Proof.
    iIntros "Hfn #Hb Hcall".
    iApply (wp_pair_frame _ "stack" "kwnames" with "Hfn"); try done.
    iIntros (a b locals Ha Hb) "Ha Hb' Hlocals". indexed_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_right_operand. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_cast_loc _ _ array); first apply val_to_of_loc. iNext.
    iApply (wp_ptr_neg_offset _ _ _ _ _ 1 with "Hb"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hdec".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb'"). iIntros "Hb'".
    iApply (wp_cast_loc _ _ names); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hdec"). iIntros (ignored) "HR". iApply wps_exprs.
    iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb'") as "Hb'". by iFrame.
  Qed.
End Frame.
