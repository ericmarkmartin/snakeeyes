From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Length ContainerSize.
From SnakeEyes.CAPI Require Import Unary Branch ContainerSize.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps Probe SequenceCheck ContainerCode.

Local Open Scope string_scope.

Lemma container_layouts :
  ly_size struct_varobject = 24%nat /\ ly_size struct_dictionary = 48%nat /\
  ly_size struct_setobject = 200%nat /\ ly_size struct_ascii = 40%nat /\
  offset_of (sl_members struct_varobject) "ob_size" = Some 16%nat /\
  offset_of (sl_members struct_dictionary) "ma_used" = Some 16%nat /\
  offset_of (sl_members struct_setobject) "used" = Some 24%nat /\
  offset_of (sl_members struct_ascii) "length" = Some 16%nat /\
  offset_of (sl_members struct__typeobject) "tp_name" = Some 24%nat /\
  offset_of (sl_members struct__typeobject) "tp_flags" = Some 168%nat.
Proof. done. Qed.

Section Payload.
  Context `{!refinedcG Σ}.

  Definition reads_size (P : iProp Σ) e n : iProp Σ :=
    (□ ∀ Φ : val -> iProp Σ, P -∗
      (∀ v, ⌜val_to_Z v ssize_t = Some n⌝ -∗ P -∗ Φ v) -∗ WP e {{ Φ }})%I.

  Definition var_size p n := int_field p struct_varobject "ob_size" ssize_t n.
  Definition unicode_length p n := int_field p struct_ascii "length" ssize_t n.
  Definition set_size p n := int_field p struct_setobject "used" ssize_t n.
  Definition dict_size p n := int_field p struct_dictionary "ma_used" ssize_t n.

  Definition opt_cast (cast : bool) e := if cast then UnOp (CastOp PtrOp) PtrOp e else e.

  Definition payload_reader (arg : var_name) sl name cast :=
    unary_function arg (Return (use{IntOp ssize_t} ((opt_cast cast (use{PtrOp} arg)) at{sl} name)))%E.

  Lemma read_payload_field api arg sl name cast p n :
    is_Some (index_of (sl_members sl) name) ->
    fntbl_entry api (payload_reader arg sl name cast) -∗
    reads_size (int_field p sl name ssize_t n) (call_ptr api p) n.
  Proof.
    intros Hname. iIntros "#Hfn !>" (Φ) "Hfield HΦ".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    iPoseProof (read_local a p Ha) as "#Harg".
    iAssert (reads_ptr (a ↦ val_of_loc p) (opt_cast cast (use{PtrOp} (Val a))%E) p)
      as "#Hread". { destruct cast; [by iApply (read_cast with "Harg")|done]. }
    destruct cast; rewrite /subst_stmt /subst_l /subst /opt_cast /=.
    all: rewrite bool_decide_true; [|done]; wps_bind;
      iApply (read_int_field _ _ _ sl name ssize_t n _ Hname with "Hread Ha Hfield");
      iIntros (v Hv) "Ha Hfield"; iApply wps_return;
      iSplitL "Ha"; [by iApply (forget_pointer with "Ha")|];
      by iApply ("HΦ" with "[] Hfield").
  Qed.

  Lemma read_Py_SIZE api p n :
    fntbl_entry api impl_Py_SIZE -∗ reads_size (var_size p n) (call_ptr api p) n.
  Proof.
    iIntros "Hfn". iApply (read_payload_field _ "ob" struct_varobject "ob_size" true with "Hfn").
    by eexists.
  Qed.

  Lemma read_PyUnicode_GET_LENGTH api p n :
    fntbl_entry api impl_PyUnicode_GET_LENGTH -∗
    reads_size (unicode_length p n) (call_ptr api p) n.
  Proof.
    iIntros "Hfn". iApply (read_payload_field _ "op" struct_ascii "length" true with "Hfn").
    by eexists.
  Qed.

  Lemma read_set_len api p n :
    fntbl_entry api impl_set_len -∗ reads_size (set_size p n) (call_ptr api p) n.
  Proof.
    iIntros "Hfn". iApply (read_payload_field _ "so" struct_setobject "used" false with "Hfn").
    by eexists.
  Qed.

  Definition size_call_expr (api a : loc) :=
    Call (Val api) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E ].

  Lemma read_size_call a p api n P :
    has_layout_loc a void* ->
    reads_size P (call_ptr api p) n -∗
    reads_size (a ↦ val_of_loc p ∗ P) (size_call_expr api a) n.
  Proof.
    intros Ha. iIntros "#Hfn !>" (Φ) "[Ha HP] HΦ".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply ("Hfn" with "HP"). iIntros (v Hv) "HP".
    by iApply ("HΦ" with "[] [$Ha $HP]").
  Qed.

  (* The helpers cast to a concrete object type, cache that pointer in
     a local and use Py_SIZE on the variable-sized object prefix. *)
  Definition cached_fn (name : var_name) (get_size : loc) : function := {|
    f_args := [("op", void*)]; f_local_vars := [(name, void*)]; f_init := "#0";
    f_code := {["#0" :=
      (name <-{PtrOp} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} "op");
       Return (Call (Val get_size) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} name) ]))%E]}
  |}.

  Lemma read_cached_from name api get_size p n P :
    name <> "op" ->
    reads_size P (call_ptr get_size p) n -∗
    fntbl_entry api (cached_fn name get_size) -∗
    reads_size P (call_ptr api p) n.
  Proof.
    intros Hname. iIntros "#Hread #Hfn !>" (Φ) "Hfield HΦ".
    iApply (wp_one_local "op" name with "Hfn"); [done|done|done|].
    iIntros (a tmp Ha) "Ha Htmp".
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap lookup_singleton|iNext].
    rewrite /subst_stmt /subst_l /subst /=.
    rewrite (bool_decide_false ("op" = name)) /=; last congruence.
    rewrite bool_decide_true; last done. wps_bind.
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Htmp"); [apply val_of_loc_n_length|].
    iIntros (Htmp) "Htmp". wps_bind.
    iPoseProof (read_size_call tmp p _ _ _ Htmp with "Hread") as "#Hcall".
    iApply ("Hcall" with "[$Htmp $Hfield]"). iIntros (v Hv) "[Htmp Hfield]".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Htmp"; first by iApply (forget_pointer with "Htmp").
    by iApply ("HΦ" with "[] Hfield").
  Qed.

  Lemma read_cached_prefix name api get_size p n :
    name <> "op" ->
    fntbl_entry get_size impl_Py_SIZE -∗
    fntbl_entry api (cached_fn name get_size) -∗
    reads_size (var_size p n) (call_ptr api p) n.
  Proof.
    iIntros (Hname) "#Hsize #Hfn".
    iApply (read_cached_from _ _ get_size _ _ _ Hname with "[] Hfn").
    by iApply (read_Py_SIZE with "Hsize").
  Qed.

  Lemma read_cached_size (bytearray : bool) api get_size p n :
    fntbl_entry get_size impl_Py_SIZE -∗
    fntbl_entry api ((if bytearray then impl_PyByteArray_GET_SIZE else impl_PyList_GET_SIZE) get_size) -∗
    reads_size (var_size p n) (call_ptr api p) n.
  Proof.
    destruct bytearray.
    - apply (read_cached_prefix "self"). discriminate.
    - apply (read_cached_prefix "list"). discriminate.
  Qed.

  Lemma read_PyByteArray_Size api cache get_size p n :
    fntbl_entry get_size impl_Py_SIZE -∗
    fntbl_entry cache (impl_PyByteArray_GET_SIZE get_size) -∗
    fntbl_entry api (impl_PyByteArray_Size cache) -∗
    reads_size (var_size p n) (call_ptr api p) n.
  Proof.
    iIntros "#Hsize #Hcache #Hfn !>" (Φ) "Hfield HΦ".
    iPoseProof (read_cached_size true _ _ p n with "Hsize Hcache") as "#Hread".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_size_call a p _ _ _ Ha with "Hread") as "#Hcall".
    iApply ("Hcall" with "[$Ha $Hfield]"). iIntros (v Hv) "[Ha Hfield]".
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply ("HΦ" with "[] Hfield").
  Qed.
End Payload.

(* All the checked entry points branch on a rejection condition, then
   return the payload directly or via one join block. The error branch
   is unreachable when the receiver belongs to the requested family. *)
Definition payload_path fn arg (guard result : loc -> expr) :=
  ∀ a : loc, let code := subst_stmt [(arg, val_of_loc a)] <$> f_code fn in
    ∃ join fail pass,
      code !! "#0" = Some (if{IntOp i32, join}: guard a then Goto fail else Goto pass)%E /\
      (code !! pass = Some (Return (result a)) \/
        ∃ next, code !! pass = Some (Goto next) /\ code !! next = Some (Return (result a))).

Section CheckedSize.
  Context `{!refinedcG Σ}.

  Lemma read_checked_size api fn arg p n (P Q : iProp Σ) guard result :
    f_args fn = [(arg, void*)] -> f_local_vars fn = [] -> f_init fn = "#0" ->
    payload_path fn arg guard result ->
    fntbl_entry api fn -∗
    (□ ∀ a, ⌜has_layout_loc a void*⌝ -∗
      reads_flag (a ↦ val_of_loc p ∗ P) (guard a) false) -∗
    (□ ∀ a, ⌜has_layout_loc a void*⌝ -∗
      reads_size (a ↦ val_of_loc p ∗ Q) (result a) n) -∗
    reads_size (P ∗ Q) (call_ptr api p) n.
  Proof.
    iIntros (Hargs Hlocals Hinit Hpath) "#Hfn #Hguard #Hresult !>". iIntros (Φ) "[HP HQ] HΦ".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; [apply val_of_loc_n_length|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]".
      iExists (λ v, (a ↦|void*| ∗ Φ v)%I). iSplitL; last first.
      { iIntros (v) "[Ha HΦ]". by iFrame. }
      destruct (Hpath a) as (join & fail & pass & Hstart & Hpass).
      iApply wps_goto; first exact Hstart. iNext. wps_bind.
      iPoseProof ("Hguard" $! a with "[]") as "#Htest"; first done.
      iApply ("Htest" with "[$Ha $HP]"). iIntros (v Hv) "[Ha HP]".
      iApply (wps_if _ _ _ _ _ _ _ _ Hv).
      destruct Hpass as [Hret|(next & Hgoto & Hret)].
      2: iApply wps_goto; [exact Hgoto|iNext].
      all: iApply wps_goto; [exact Hret|iNext]; wps_bind;
        iPoseProof ("Hresult" $! a with "[]") as "#Hread"; [done|];
        iApply ("Hread" with "[$Ha $HQ]"); iIntros (r Hr) "[Ha HQ]";
        iApply wps_return; iSplitL "Ha"; [by iApply (forget_pointer with "Ha")|];
        by iApply ("HΦ" with "[] [$HP $HQ]").
  Qed.
End CheckedSize.
