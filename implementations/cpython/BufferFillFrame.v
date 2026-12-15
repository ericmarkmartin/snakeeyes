From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferAccess.
From SnakeEyes.CAPI Require Import Branch Stack Ssize BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import Fields BufferCode BufferRequest BufferFlags.

Local Open Scope string_scope.

Record fill_env := FillEnv {
  fill_error_cell : loc;
  fill_filename : loc;
  fill_fmt : loc;
  fill_write_message : loc;
  fill_null_message : loc;
  fill_set_error : loc;
  fill_bad : loc;
  fill_retain : loc;
}.

Definition fill_body env := impl_PyBuffer_FillInfo (fill_error_cell env) (fill_filename env)
  (fill_fmt env) (fill_write_message env) (fill_null_message env)
  (fill_set_error env) (fill_bad env) (fill_retain env).

Record fill_frame := FillFrame {
  fill_view : loc;
  fill_owner : loc;
  fill_base : loc;
  fill_length : loc;
  fill_readonly : loc;
  fill_flags : loc;
}.

Definition fill_layout frame :=
  has_layout_loc (fill_view frame) void* /\ has_layout_loc (fill_owner frame) void* /\
  has_layout_loc (fill_base frame) void* /\ has_layout_loc (fill_length frame) (it_layout i64) /\
  has_layout_loc (fill_readonly frame) (it_layout i32) /\ has_layout_loc (fill_flags frame) (it_layout i32).

Definition fill_blocks env frame :=
  subst_stmt [("view", val_of_loc (fill_view frame)); ("obj", val_of_loc (fill_owner frame));
    ("buf", val_of_loc (fill_base frame)); ("len", val_of_loc (fill_length frame));
    ("readonly", val_of_loc (fill_readonly frame)); ("flags", val_of_loc (fill_flags frame))]
    <$> f_code (fill_body env).

Ltac fill_jump :=
  iApply wps_goto;
    [rewrite /fill_blocks lookup_fmap /fill_body;
     cbn [impl_PyBuffer_FillInfo f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Definition fill_label ro flags :=
  if bad_flags flags then "#16"
  else if (write_request flags && ro)%bool then "#14" else "#2".

Section Frame.
  Context `{!refinedcG Σ}.

  Definition fill_stack frame p h q len ro flags : iProp Σ :=
    (fill_view frame ↦ val_of_loc p ∗ fill_owner frame ↦ val_of_loc h ∗
      fill_base frame ↦ val_of_loc q ∗ fill_length frame ↦ len ∗
      fill_readonly frame ↦ ro ∗ fill_flags frame ↦ flags)%I.

  Definition fill_post frame (Φ : val -> iProp Σ) u : iProp Σ :=
    (fill_view frame ↦|void*| ∗ fill_owner frame ↦|void*| ∗ fill_base frame ↦|void*| ∗
      fill_length frame ↦|it_layout i64| ∗ fill_readonly frame ↦|it_layout i32| ∗
      fill_flags frame ↦|it_layout i32| ∗ Φ u)%I.

  Lemma wp_fill_frame env api p h q len ro flags n readonly request (Φ : val -> iProp Σ) :
    index_value len n -> int_value ro (bool_to_Z readonly) -> int_value flags request ->
    fntbl_entry api (fill_body env) -∗
    (∀ frame, ⌜fill_layout frame⌝ -∗ fill_stack frame p h q len ro flags -∗
       WPs Goto "#0" {{ fill_blocks env frame, fill_post frame Φ }}) -∗
    WP fill_info_call api (p,h,q,len,ro,flags) {{ Φ }}.
  Proof.
    iIntros (Hn Hro Hflags) "Hapi Hbody".
    have Hargs : f_args (fill_body env) = [("view",void*); ("obj",void*); ("buf",void*);
      ("len",it_layout i64); ("readonly",it_layout i32); ("flags",it_layout i32)] by done.
    have Hlocals : f_local_vars (fill_body env) = [] by done.
    have Hinit : f_init (fill_body env) = "#0" by done.
    iApply (wp_call (val_of_loc api)
      [val_of_loc p;val_of_loc h;val_of_loc q;len;ro;flags] with "Hapi").
    - apply val_to_of_loc.
    - rewrite Hargs. do 3 (constructor; first apply val_of_loc_n_length).
      constructor; first exact (val_to_Z_length _ _ _ Hn).
      constructor; first exact (val_to_Z_length _ _ _ Hro).
      constructor; [exact (val_to_Z_length _ _ _ Hflags)|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? l1 ? Ha H1]; subst.
      inversion H1 as [|b ? l2 ? Hb H2]; subst.
      inversion H2 as [|c ? l3 ? Hc H3]; subst.
      inversion H3 as [|d ? l4 ? Hd H4]; subst.
      inversion H4 as [|e ? l5 ? He H5]; subst.
      inversion H5 as [|f ? l6 ? Hf H6]; subst.
      inversion H6; subst.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & He & Hf & _)".
      set frame := FillFrame a b c d e f. iExists (fill_post frame Φ). iSplitL.
      + iApply ("Hbody" $! frame with "[] [$Ha $Hb $Hc $Hd $He $Hf]").
        iPureIntro. by repeat split.
      + iIntros (u) "(Ha & Hb & Hc & Hd & He & Hf & HΦ)". simpl. by iFrame.
  Qed.

  Lemma finish_fill frame p h q len ro flags n readonly request Φ r :
    fill_layout frame -> index_value len n -> int_value ro (bool_to_Z readonly) ->
    int_value flags request ->
    fill_stack frame p h q len ro flags -∗ Φ r -∗ fill_post frame Φ r.
  Proof.
    iIntros ((Ha & Hb & Hc & Hd & He & Hf) Hn Hro Hflags) "(Ha & Hb & Hc & Hd & He & Hf) HΦ".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iPoseProof (forget_int _ _ _ _ Hd Hn with "Hd") as "Hd".
    iPoseProof (forget_int _ _ _ _ He Hro with "He") as "He".
    iPoseProof (forget_int _ _ _ _ Hf Hflags with "Hf") as "Hf". by iFrame.
  Qed.

  Lemma wps_fill_guards env frame p h q len ro flags readonly request Φ :
    fill_layout frame -> int_value ro (bool_to_Z readonly) -> int_value flags request ->
    loc_in_bounds p 80 -∗ fill_stack frame p h q len ro flags -∗
    (fill_stack frame p h q len ro flags -∗
      WPs Goto (fill_label readonly request) {{ fill_blocks env frame, Φ }}) -∗
    WPs Goto "#0" {{ fill_blocks env frame, Φ }}.
  Proof.
    iIntros ((Ha & _ & _ & _ & He & Hf) Hro Hflags) "#Hp (Ha & Hb & Hc & Hd & He & Hf) Hnext".
    iAssert (loc_in_bounds p 0) as "#Hbounds".
    { iApply (loc_in_bounds_shorten with "Hp"). lia. }
    fill_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_test_nonnull with "Hbounds"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    fill_jump. fill_jump. iApply (wps_nonzero _ _ _ _ _ _ _ _ Hf Hflags with "Hf").
    iIntros "Hf". case_bool_decide as Hnz; last first.
    { subst request. fill_jump. by iApply ("Hnext" with "[$Ha $Hb $Hc $Hd $He $Hf]"). }
    fill_jump. wps_bind. iApply (read_bad_flags _ _ _ Hf Hflags with "Hf").
    iIntros (u Hu) "Hf". iApply (wps_if _ _ _ _ _ _ _ _ Hu).
    rewrite /fill_label. destruct (bad_flags request).
    { by iApply ("Hnext" with "[$Ha $Hb $Hc $Hd $He $Hf]"). }
    fill_jump. fill_jump. wps_bind. iApply (read_conflict _ _ _ _ _ _ Hf He Hflags Hro with "[$Hf $He]").
    iIntros (v Hv) "[Hf He]". iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct (write_request request && readonly)%bool; last fill_jump.
    all: by iApply ("Hnext" with "[$Ha $Hb $Hc $Hd $He $Hf]").
  Qed.
End Frame.
