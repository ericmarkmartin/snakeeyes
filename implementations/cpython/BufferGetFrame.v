From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferAccess.
From SnakeEyes.CAPI Require Import Stack Branch BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import Fields BufferCode BufferRequest BufferMethods.

Local Open Scope string_scope.

Record get_env := GetEnv {
  get_type_cell : loc;
  get_filename : loc;
  get_format : loc;
  get_type : loc;
  get_bad : loc;
  get_type_error : loc;
}.

Definition get_body env := impl_PyObject_GetBuffer (get_type_cell env)
  (get_filename env) (get_format env) (get_type env) (get_bad env) (get_type_error env).

Record get_frame := GetFrame {
  get_object : loc;
  get_view : loc;
  get_flags : loc;
  get_result : loc;
  get_table : loc;
}.

Definition get_layout frame :=
  has_layout_loc (get_object frame) void* /\ has_layout_loc (get_view frame) void* /\
  has_layout_loc (get_flags frame) (it_layout i32).

Definition get_blocks env frame :=
  subst_stmt [("obj", val_of_loc (get_object frame)); ("view", val_of_loc (get_view frame));
    ("flags", val_of_loc (get_flags frame)); ("res", val_of_loc (get_result frame));
    ("pb", val_of_loc (get_table frame))] <$> f_code (get_body env).

Ltac get_jump :=
  iApply wps_goto; [by rewrite /get_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition get_stack frame h p v : iProp Σ :=
    (get_object frame ↦ val_of_loc h ∗ get_view frame ↦ val_of_loc p ∗
     get_flags frame ↦ v ∗ get_result frame ↦|it_layout i32| ∗ get_table frame ↦|void*|)%I.

  Definition get_post frame (Φ : val -> iProp Σ) v : iProp Σ :=
    (get_object frame ↦|void*| ∗ get_view frame ↦|void*| ∗ get_flags frame ↦|it_layout i32| ∗
     get_result frame ↦|it_layout i32| ∗ get_table frame ↦|void*| ∗ Φ v)%I.

  Lemma wp_get_frame env api h p v flags (Φ : val -> iProp Σ) :
    int_value v flags ->
    fntbl_entry api (get_body env) -∗
    (∀ frame, ⌜get_layout frame⌝ -∗ get_stack frame h p v -∗
       WPs Goto "#0" {{ get_blocks env frame, get_post frame Φ }}) -∗
    WP get_call api (h,p,v) {{ Φ }}.
  Proof.
    iIntros (Hv) "Hapi Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc h;val_of_loc p;v] with "Hapi").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length).
      constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? l1 ? Ha H1]; subst.
      inversion H1 as [|b ? l2 ? Hb H2]; subst.
      inversion H2 as [|c ? l3 ? Hc H3]; subst. inversion H3; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|r [|m [|? ?]]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iDestruct "Hlocals" as "(Hr & Hm & _)".
      iExists (get_post (GetFrame a b c r m) Φ). iSplitL.
      + iApply ("Hbody" $! (GetFrame a b c r m) with "[] [$Ha $Hb $Hc $Hr $Hm]").
        iPureIntro. by repeat split.
      + iIntros (u) "(Ha & Hb & Hc & Hr & Hm & HΦ)". by iFrame.
  Qed.

  Lemma finish_get frame h p v flags Φ r :
    get_layout frame -> int_value v flags ->
    get_stack frame h p v -∗ Φ r -∗ get_post frame Φ r.
  Proof.
    iIntros ((Ha & Hb & Hc) Hv) "(Ha & Hb & Hc & Hr & Hm) HΦ".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_int _ _ _ _ Hc Hv with "Hc") as "Hc". by iFrame.
  Qed.

  Lemma wps_get_flags env frame h p v flags Φ :
    get_layout frame -> int_value v flags ->
    get_stack frame h p v -∗
    (get_stack frame h p v -∗ WPs Goto (if bad_flags flags then "#6" else "#1")
       {{ get_blocks env frame, Φ }}) -∗
    WPs Goto "#0" {{ get_blocks env frame, Φ }}.
  Proof.
    iIntros ((_ & _ & Hc) Hv) "(Ha & Hb & Hc & Hr & Hm) Hnext".
    get_jump. iApply (wps_nonzero _ _ _ _ _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
    case_bool_decide as Hnz; last first.
    { subst flags. get_jump.
      by iApply ("Hnext" with "[$Ha $Hb $Hc $Hr $Hm]"). }
    get_jump. wps_bind. iApply (read_bad_flags _ _ _ Hc Hv with "Hc").
    iIntros (u Hu) "Hc". iApply (wps_if _ _ _ _ _ _ _ _ Hu).
    destruct (bad_flags flags); last get_jump.
    all: by iApply ("Hnext" with "[$Ha $Hb $Hc $Hr $Hm]").
  Qed.

  Lemma wps_select_get env frame h p v flags target (R : iProp Σ) (Φ : val -> iProp Σ) :
    get_layout frame -> int_value v flags ->
    fntbl_entry (get_type env) impl_Py_TYPE -∗
    get_stack frame h p v -∗ buffer_loan h "bf_getbuffer" target R -∗
    (R -∗ match target with
     | Some fn => WP get_call (fn_loc fn) (h,p,v) {{ r, ⌜is_Some (val_to_Z r i32)⌝ ∗ Φ r }}
     | None => get_stack frame h p v -∗ WPs Goto "#3" {{ get_blocks env frame, get_post frame Φ }}
     end) -∗
    WPs Goto "#1" {{ get_blocks env frame, get_post frame Φ }}.
  Proof.
    iIntros (Hl Hv) "#Htype (Ha & Hb & Hc & Hr & Hm) Hloan Hnext".
    pose proof Hl as (Ha & Hb & Hc). get_jump.
    iApply (wps_buffer_table _ _ _ _ _ _ _ _ _ _ Ha with "Htype Ha Hm Hloan").
    iIntros (table Hm) "Ha Hm Hslot Hclose". wps_bind.
    iPoseProof (read_local _ table Hm) as "#Htable".
    iApply (wp_missing_method _ _ _ struct_buffer "bf_getbuffer" _ _ ltac:(by eexists) with "Htable Hm Hslot").
    iIntros "Hm Hslot". destruct target as [fn|].
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. get_jump. get_jump.
      wps_bind. iApply wp_call_bind.
      iApply (read_buffer_slot _ _ "bf_getbuffer" fn ltac:(by eexists) Hm with "[$Hm $Hslot]").
      iIntros "[Hm Hslot]". simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_int_local _ _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
      iApply (wp_wand with "(Hnext (Hclose Hslot))").
      iIntros (u) "[%Hu HΦ]". destruct Hu as [n Hu].
      iApply (wps_store _ _ _ (IntOp i32) with "Hr"); first exact (val_to_Z_length _ _ _ Hu).
      iIntros (Hr) "Hr". wps_bind. iApply (wp_int_local _ _ _ _ _ Hr Hu with "Hr").
      iIntros "Hr". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hr Hu with "Hr") as "Hr".
      iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
      by iApply (finish_get _ _ _ _ _ _ _ Hl Hv with "[$Ha $Hb $Hc $Hr $Hm] HΦ").
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm".
      by iApply ("Hnext" with "(Hclose Hslot) [$Ha $Hb $Hc $Hr $Hm]").
  Qed.
End Frame.
