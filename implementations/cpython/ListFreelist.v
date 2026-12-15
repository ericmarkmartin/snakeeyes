From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import Fields Thread GCInterpreter ReserveFields ListNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition list_object_state interp := interp at{struct__is}ₗ "object_state".
Definition object_freelists interp :=
  (list_object_state interp) at{struct__py_object_state}ₗ "freelists".
Definition list_freelist interp :=
  (object_freelists interp) at{struct__Py_object_freelists}ₗ "lists".

Lemma list_freelist_layout interp :
  ly_size struct__ts = 312%nat /\
  offset_of (sl_members struct__ts) "interp" = Some 16%nat /\
  Z.of_nat (ly_size struct__is) = 194984 /\
  list_freelist interp = interp +ₗ 11208 /\
  ly_size struct__Py_list_freelist = 648%nat /\
  offset_of (sl_members struct__Py_list_freelist) "items" = Some 0%nat /\
  offset_of (sl_members struct__Py_list_freelist) "numfree" = Some 640%nat.
Proof.
  rewrite /list_freelist /object_freelists /list_object_state /GetMemberLoc !shift_loc_assoc.
  vm_compute. done.
Qed.

Section Address.
  Context `{!refinedcG Σ}.

  Definition freelist_context tls t interp : iProp Σ :=
    (loc_in_bounds interp (ly_size struct__is) ∗ thread_cell tls t ∗ interpreter_field t interp)%I.

  Lemma freelist_bounds interp :
    loc_in_bounds interp (ly_size struct__is) -∗
    loc_in_bounds (list_object_state interp) (ly_size struct__py_object_state) ∗
    loc_in_bounds (object_freelists interp) (ly_size struct__Py_object_freelists) ∗
    loc_in_bounds (list_freelist interp) (ly_size struct__Py_list_freelist).
  Proof.
    iIntros "#Hb".
    iPoseProof (embedded_bounds struct__is struct__py_object_state "object_state" interp
      ltac:(vm_compute; done) with "Hb") as "#Hobj".
    iPoseProof (embedded_bounds struct__py_object_state struct__Py_object_freelists
      "freelists" (list_object_state interp) ltac:(vm_compute; done) with "Hobj") as "#Hf".
    iFrame "Hobj Hf".
    iApply (embedded_bounds struct__Py_object_freelists struct__Py_list_freelist
      "lists" (object_freelists interp) with "Hf"). vm_compute. done.
  Qed.

  Lemma wp__Py_object_freelists_GET api get tls t interp :
    fntbl_entry api (impl__Py_object_freelists_GET get) -∗
    fntbl_entry get (impl__PyThreadState_GET tls) -∗ freelist_context tls t interp -∗
    WP Call (Val api) [] {{ v, ⌜v = val_of_loc (object_freelists interp)⌝ ∗
      freelist_context tls t interp }}.
  Proof.
    iIntros "Hapi Hget (#Hb & Hcell & Hfield)".
    iPoseProof (gc_thread_get _ _ t with "Hget") as "#Hthread".
    iApply (wp_thread_frame with "Hapi"); [done|done|done|].
    iIntros (a) "Ha". iApply wps_goto; first by rewrite /thread_blocks lookup_fmap /=.
    iNext. remember struct__is as sl. rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_get_thread _ _ _ tt None with "Hthread Hcell Ha").
    iIntros (Ha) "Ha Hcell". wps_bind. subst sl.
    iPoseProof (read_local _ t Ha) as "#Hlocal".
    iPoseProof (read_field _ _ _ struct__ts "interp" interp ltac:(by eexists)
      with "Hlocal") as "#Hread".
    iPoseProof (freelist_bounds with "Hb") as "(#Hobj & _)".
    iPoseProof (read_embedded _ _ _ struct__is "object_state" ltac:(by eexists)
      with "Hb Hread") as "#Hstate".
    iPoseProof (read_embedded _ _ _ struct__py_object_state "freelists" ltac:(by eexists)
      with "Hobj Hstate") as "#Hlists".
    iApply ("Hlists" with "[$Ha $Hfield]"). iIntros "[Ha Hfield]". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame "Hb ∗".
  Qed.

  Lemma wp_pointer_temp fn api name (Φ : val -> iProp Σ) :
    f_args fn = [] -> f_local_vars fn = [(name, void*)] -> f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ a, a ↦|void*| -∗
      WPs Goto "#0" {{ subst_stmt [(name, val_of_loc a)] <$> f_code fn,
        λ v, a ↦|void*| ∗ Φ v }}) -∗
    WP Call (Val api) [] {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit) "Hapi Hbody".
    iApply (wp_call (val_of_loc api) [] with "Hapi"); first apply val_to_of_loc.
    - rewrite Hargs. constructor.
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals _) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|a [|? ?]]; try discriminate. simpl.
      iDestruct "Hlocals" as "[Ha _]". iExists (λ v, (a ↦|void*| ∗ Φ v)%I).
      iSplitL; first by iApply "Hbody". iIntros (v) "[Ha Hpost]". by iFrame.
  Qed.

  Lemma wp_get_list_freelist api lists get tls t interp :
    fntbl_entry api (impl_get_list_freelist lists) -∗
    fntbl_entry lists (impl__Py_object_freelists_GET get) -∗
    fntbl_entry get (impl__PyThreadState_GET tls) -∗ freelist_context tls t interp -∗
    WP Call (Val api) [] {{ v, ⌜v = val_of_loc (list_freelist interp)⌝ ∗
      freelist_context tls t interp }}.
  Proof.
    iIntros "Hapi Hlists Hget Hctx".
    iApply (wp_pointer_temp _ _ "freelists" with "Hapi"); try done.
    iIntros (a) "Ha". iApply wps_goto; first by rewrite lookup_fmap /=.
    iNext. remember struct__Py_object_freelists as sl.
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (wp__Py_object_freelists_GET with "Hlists Hget Hctx") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(-> & #Hb & Hcell & Hfield)".
    iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
    iIntros (Ha) "Ha". wps_bind. subst sl.
    iPoseProof (read_local _ (object_freelists interp) Ha) as "#Hlocal".
    iPoseProof (freelist_bounds with "Hb") as "(_ & #Hf & _)".
    iPoseProof (read_embedded _ _ _ struct__Py_object_freelists "lists" ltac:(by eexists)
        with "Hf Hlocal") as "#Hlist".
    iApply ("Hlist" with "Ha"). iIntros "Ha". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplit; first done. by iFrame "Hb ∗".
  Qed.
End Address.
