From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary StackPair Branch.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch SequenceCheck
  GCLinkControls ReferenceCode Increment ReferenceWrappers ListAppendCode ListCells ListTake.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition append_body env :=
  impl_PyList_Append (append_filename env) (append_feature env) (append_type env)
    (append_bad env) (append_take env) (append_newref env).

Section Append.
  Context `{!refinedcG Σ}.

  Definition append_entries env api : iProp Σ :=
    (fntbl_entry api (append_body env) ∗
     fntbl_entry (append_type env) impl_Py_TYPE ∗
     fntbl_entry (append_feature env) impl_PyType_HasFeature ∗
     fntbl_entry (append_newref env) (impl__Py_NewRef (append_inc env)) ∗
     fntbl_entry (append_inc env) impl_Py_INCREF ∗ take_entries env)%I.

  Definition append_status (Φ : val -> iProp Σ) v :=
    (⌜is_Some (val_to_Z v i32)⌝ ∗ Φ v)%I.

  (* The valid-input guard is proved from the actual feature and object
     fields. Retain and the chosen continuation can share a linear count
     with the failure path, where the retained reference must be released. *)
  Lemma wp_PyList_Append_valid env api p t flags q n cap (Φ : val -> iProp Σ) :
    feature flags (1 ≪ 25) = true ->
    append_entries env api -∗ object_type p t -∗ type_flags t flags -∗
    loc_in_bounds q 0 -∗ list_size_cell p n -∗ list_capacity p cap -∗
    (fntbl_entry (append_inc env) impl_Py_INCREF -∗ object_type p t -∗ type_flags t flags -∗
      WP call_ptr (append_inc env) q {{ _, take_continuation env p q n cap (append_status Φ) }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros (Hflag) "(#Hfn & #Htype & #Hfeat & #Hnew & #Hinc & #Htake) Hp Hflags #Hq Hn Hcap HK".
    iApply (wp_pair_local (it_layout i32) "op" "newitem" "ret" with "Hfn"); try done.
    iIntros (a b m Ha Hb) "Ha Hb Hm".
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iPoseProof (read_feature_bit _ _ _ t flags 25 ltac:(done) ltac:(done) ltac:(done)
      with "Hfeat Hget") as "#Hread".
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_and_left.
    iApply ("Hread" with "[$Ha $Hp $Hflags]"). iIntros (v Hv) "((Ha & Hp) & Hflags)".
    rewrite Hflag in Hv. rewrite /LogicalAnd. iApply (wp_if_int _ _ _ _ _ 1); first done.
    set rhs := ((use{PtrOp} (Val b)) !={PtrOp,PtrOp,i32} NULL)%E. wp_bind. subst rhs.
    iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iDestruct (loc_in_bounds_has_alloc_id with "Hq") as %[id Hid].
    iApply (wp_reference_test _ _ _ (val_to_of_loc q) with "[]").
    { by iApply wp_if_precond_alloc. }
    rewrite bool_decide_true; last by intros ->.
    iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_local a p Ha) as "#Hself".
    iPoseProof (read_local b q Hb) as "#Hitem".
    iPoseProof (read_cast with "Hself") as "#Hself'".
    iPoseProof (read_cast with "Hitem") as "#Hitem'".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hself'" with "Ha"). iIntros "Ha".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hitem'" with "Hb"). iIntros "Hb".
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc q) with "Hnew").
    iPoseProof ("HK" with "Hinc Hp Hflags") as "Hretain".
    iApply (wp_wand with "Hretain"). iIntros (u) "Hcont".
    iPoseProof (wp__PyList_AppendTakeRef with "Htake Hn Hcap Hcont") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr HΦ]". destruct Hr as [z Hr].
    iApply (wps_store _ _ _ (IntOp i32) with "Hm"); first exact (val_to_Z_length _ _ _ Hr).
    iIntros (Hm) "Hm". wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hm Hr with "Hm"). iIntros "Hm".
    iApply wps_return. iFrame "HΦ".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    by iApply (forget_int _ _ _ _ Hm Hr with "Hm").
  Qed.

  (* p and q may coincide. The prefix and any other spare slots can be
     framed. Capacity representability follows from the stored value. *)
  Theorem wp_PyList_Append_spare_exact env api p t flags q k n cap base :
    feature flags (1 ≪ 25) = true -> 0 <= n < cap ->
    append_entries env api -∗ object_type p t -∗ type_flags t flags -∗
    low_count q k -∗ list_size_cell p n -∗ list_capacity p cap -∗
    list_items p base -∗ (base offset{void*}ₗ n) ↦|void*| -∗
    WP call_pair api p q {{ v, ⌜v = i2v 0 i32⌝ ∗
      object_type p t ∗ type_flags t flags ∗ low_count q (incremented k) ∗
      list_size_cell p (n+1) ∗ list_capacity p cap ∗ list_items p base ∗
      (base offset{void*}ₗ n) ↦ val_of_loc q }}.
  Proof.
    iIntros (Hflag Hspare) "#Hentries Hp Hflags Hcount Hn Hcap Hitems Hslot".
    iAssert (loc_in_bounds q 0) as "#Hq".
    { iDestruct "Hcount" as "[#Hbounds _]". iApply (loc_in_bounds_shorten with "Hbounds"). lia. }
    iApply (wp_PyList_Append_valid _ _ _ _ _ _ _ _ _ Hflag
      with "Hentries Hp Hflags Hq Hn Hcap").
    iIntros "#Hinc Hp Hflags".
    iPoseProof (wp_Py_INCREF with "Hinc Hcount") as "Hretain".
    iApply (wp_wand with "Hretain"). iIntros (r) "Hcount".
    rewrite /take_continuation decide_True; last lia.
    iExists base. iFrame "Hitems Hslot". iIntros "Hn Hcap Hitems Hslot".
    rewrite /append_status. iFrame. iPureIntro. split; first by exists 0. done.
  Qed.

  Theorem wp_PyList_Append_spare env api p t flags q k n cap base :
    feature flags (1 ≪ 25) = true -> 0 <= n < cap ->
    append_entries env api -∗ object_type p t -∗ type_flags t flags -∗
    low_count q k -∗ list_size_cell p n -∗ list_capacity p cap -∗
    list_items p base -∗ (base offset{void*}ₗ n) ↦|void*| -∗
    WP call_pair api p q {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      object_type p t ∗ type_flags t flags ∗ low_count q (incremented k) ∗
      list_size_cell p (n+1) ∗ list_capacity p cap ∗ list_items p base ∗
      (base offset{void*}ₗ n) ↦ val_of_loc q }}.
  Proof.
    iIntros (Hflag Hspare) "#Hentries Hp Hflags Hcount Hn Hcap Hitems Hslot".
    iPoseProof (wp_PyList_Append_spare_exact _ _ _ _ _ _ _ _ _ _ Hflag Hspare
      with "Hentries Hp Hflags Hcount Hn Hcap Hitems Hslot") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> Hpost]". by iFrame.
  Qed.
End Append.
