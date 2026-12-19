From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Protocol.
From SnakeEyes.CAPI Require Import Unary Branch Protocol.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps ProtocolCode Probe.

Local Open Scope string_scope.

Definition feature flags mask := bool_decide (Z.land flags mask <> 0).
Definition dict_subclass : Z := 1 ≪ 29.

Section Features.
  Context `{!refinedcG Σ}.

  Definition int_field (l : loc) (sl : struct_layout) (name : var_name)
      (it : int_type) (n : Z) : iProp Σ :=
    (loc_in_bounds l (ly_size sl) ∗
      ⌜has_layout_loc (l at{sl}ₗ name) (it_layout it)⌝ ∗
      ∃ q v, ⌜val_to_Z v it = Some n⌝ ∗ (l at{sl}ₗ name) ↦{q} v)%I.

  (* Keep the caller's exact byte representation and permission.
     The usual field view hides both after a read. *)
  Definition int_storage (l : loc) (sl : struct_layout) (name : var_name)
      (it : int_type) (n : Z) (q : Qp) (v : val) : iProp Σ :=
    (loc_in_bounds l (ly_size sl) ∗
      ⌜has_layout_loc (l at{sl}ₗ name) (it_layout it)⌝ ∗ ⌜val_to_Z v it = Some n⌝ ∗
      (l at{sl}ₗ name) ↦{q} v)%I.

  Lemma int_field_storage l sl name it n :
    int_field l sl name it n ⊣⊢ ∃ q v, int_storage l sl name it n q v.
  Proof.
    iSplit.
    - iIntros "(Hb & Hl & H)". iDestruct "H" as (q v) "H".
      iExists q,v. by iFrame.
    - iIntros "H". iDestruct "H" as (q v) "($ & $ & H)". by iExists q,v.
  Qed.

  Lemma read_int_storage P e l sl name it n q v (Φ : val -> iProp Σ) :
    is_Some (index_of (sl_members sl) name) ->
    reads_ptr P e l -∗ P -∗ int_storage l sl name it n q v -∗
    (⌜val_to_Z v it = Some n⌝ -∗ P -∗ int_storage l sl name it n q v -∗ Φ v) -∗
    WP (use{IntOp it} (e at{sl} name))%E {{ Φ }}.
  Proof.
    intros Hname. iIntros "#Hread HP Hfield HΦ". wp_bind.
    iApply ("Hread" with "HP"). iIntros "HP".
    iDestruct "Hfield" as "(#Hbounds & %Hlayout & %Hv & Hf)". wp_bind.
    iApply (wp_get_member with "Hbounds"); [apply val_to_of_loc|done|].
    iNext. iApply (wp_deref with "Hf");
      [by right|apply val_to_of_loc|done|exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Hf". rewrite (mem_cast_id_int _ _ _ Hv).
    iApply ("HΦ" with "[] HP [Hf]"); first done.
    by iFrame "Hbounds Hf".
  Qed.

  Lemma read_int_field P e l sl name it n (Φ : val -> iProp Σ) :
    is_Some (index_of (sl_members sl) name) ->
    reads_ptr P e l -∗ P -∗ int_field l sl name it n -∗
    (∀ v, ⌜val_to_Z v it = Some n⌝ -∗ P -∗ int_field l sl name it n -∗ Φ v) -∗
    WP (use{IntOp it} (e at{sl} name))%E {{ Φ }}.
  Proof.
    intros Hname. iIntros "Hread HP Hfield HΦ".
    iEval (rewrite int_field_storage) in "Hfield".
    iDestruct "Hfield" as (q v) "Hfield".
    iApply (read_int_storage _ _ _ _ _ _ _ q v _ Hname with "Hread HP Hfield").
    iIntros (Hv) "HP Hfield". iApply ("HΦ" with "[//] HP"). rewrite int_field_storage. by iExists q,v.
  Qed.

  Lemma wp_int_ne (v u : val) it n m (Φ : val -> iProp Σ) :
    val_to_Z v it = Some n ->
    val_to_Z u it = Some m ->
    ▷ Φ (i2v (bool_to_Z (bool_decide (n <> m))) i32) -∗
    WP BinOp (NeOp i32) (IntOp it) (IntOp it) (Val v) (Val u) {{ Φ }}.
  Proof.
    iIntros (Hv Hu) "H".
    iApply (wp_binop_det_pure (i2v (bool_to_Z (bool_decide (n <> m))) i32)); last done.
    intros σ result. split.
    - inversion 1; simplify_eq/=.
      all: try match goal with H : val_of_Z _ _ None = Some _ |- _ =>
        rewrite val_of_Z_bool in H; congruence end.
    - intros ->. eapply RelOpII; [|exact Hv|exact Hu|apply val_of_Z_bool]. done.
  Qed.

  Definition type_flags t flags := int_field t struct__typeobject "tp_flags" u64 flags.

  Definition flag_storage t flags q raw :=
    int_storage t struct__typeobject "tp_flags" u64 flags q raw.

  Lemma read_feature_storage api t flags q raw (u : val) mask :
    val_to_Z u u64 = Some mask ->
    fntbl_entry api impl_PyType_HasFeature -∗
    reads_flag (flag_storage t flags q raw) (Call (Val api) [Val t; Val u]) (feature flags mask).
  Proof.
    intros Hu. iIntros "#Hfn !>" (Φ) "Hflags HΦ".
    have Hmask := val_to_Z_length _ _ _ Hu.
    iApply (wp_call (val_of_loc api) [val_of_loc t; u] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|]. constructor; [done|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|m ? rest ? Hm Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|tmp [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hm & _)". iDestruct "Hlocals" as "[Htmp _]".
      iExists (λ v, (a ↦|void*| ∗ m ↦|it_layout u64| ∗ tmp ↦|it_layout u64| ∗ Φ v)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hm & Htmp & HΦ)". by iFrame. }
      iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
      rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iPoseProof (read_local a t Ha) as "#Hlocal".
      iApply (read_int_storage _ _ _ struct__typeobject "tp_flags" u64 flags q raw _
        ltac:(by eexists) with "Hlocal Ha Hflags"). iIntros (Hv) "Ha Hflags".
      have Hflags := val_to_Z_length _ _ _ Hv.
      iApply (wps_store _ _ _ (IntOp u64) with "Htmp"); first done.
      iIntros (Htmp) "Htmp". wps_bind.
      wp_bind. iApply (wp_deref with "Htmp"); [by right|apply val_to_of_loc|done|done|].
      iNext. iIntros (st) "Htmp". rewrite (mem_cast_id_int _ _ _ Hv).
      wp_bind. iApply (wp_deref with "Hm"); [by right|apply val_to_of_loc|done|done|].
      iNext. iIntros (st') "Hm". rewrite (mem_cast_id_int _ _ _ Hu).
      wp_bind. iApply (wp_int_arithop _ _ _ _ flags mask (Z.land flags mask));
        [done|done|done|done|]. iIntros (r Hr). iNext.
      wp_bind. iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext.
      iApply (wp_int_ne _ _ _ (Z.land flags mask) 0); [by eapply val_to_of_Z|done|].
      iNext. iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iSplitL "Hm"; first by iExists u; iFrame.
      iSplitL "Htmp"; first by iExists raw; iFrame.
      iApply ("HΦ" with "[] Hflags"). by rewrite i2v_bool_Some.
  Qed.

  Lemma read_PyType_HasFeature api t flags (u : val) mask :
    val_to_Z u u64 = Some mask ->
    fntbl_entry api impl_PyType_HasFeature -∗
    reads_flag (type_flags t flags) (Call (Val api) [Val t; Val u]) (feature flags mask).
  Proof.
    intros Hu. iIntros "#Hfn !>" (Φ) "Hflags HΦ".
    iEval (rewrite /type_flags int_field_storage) in "Hflags".
    iDestruct "Hflags" as (q v) "Hflags".
    iPoseProof (read_feature_storage api t flags q v u mask Hu with "Hfn") as "#Htest".
    iApply ("Htest" with "Hflags"). iIntros (r Hr) "Hflags".
    iApply ("HΦ" with "[//]"). rewrite /type_flags int_field_storage. by iExists q,v.
  Qed.

  Definition feature_bit_expr n : expr :=
    BinOp ShlOp (IntOp u64) (IntOp u64) (i2v 1 u64)
      (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v n i32)).

  Lemma read_feature_bit_storage P e api t flags n q raw :
    n ∈ i32 -> n ∈ u64 -> int_arithop_sidecond u64 1 n (1 ≪ n) ShlOp ->
    fntbl_entry api impl_PyType_HasFeature -∗
    reads_ptr P e t -∗
    reads_flag (P ∗ flag_storage t flags q raw) (Call (Val api) [e; feature_bit_expr n])
      (feature flags (1 ≪ n)).
  Proof.
    intros Hn Hn' Hshift. iIntros "#Hfn #Hread !>" (Φ) "[HP Hflags] HΦ".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hread" with "HP"). iIntros "HP".
    rewrite /feature_bit_expr. wp_bind.
    iApply (wp_integer_cast _ _ n); [|done|].
    { destruct (val_of_Z_is_Some None i32 n Hn) as [r Hr].
      rewrite /i2v Hr. by eapply val_to_of_Z. }
    iIntros (v Hv).
    iApply (wp_int_arithop _ _ _ _ 1 n (1 ≪ n)); [done|done|done|done|].
    iIntros (r Hr). iNext.
    iPoseProof (read_feature_storage api t flags q raw r (1 ≪ n)
      ltac:(by eapply val_to_of_Z) with "Hfn") as "#Hfeature".
    iApply ("Hfeature" with "Hflags"). iIntros (u Hu) "Hflags".
    by iApply ("HΦ" with "[] [$HP $Hflags]").
  Qed.

  Lemma read_feature_bit P e api t flags n :
    n ∈ i32 -> n ∈ u64 -> int_arithop_sidecond u64 1 n (1 ≪ n) ShlOp ->
    fntbl_entry api impl_PyType_HasFeature -∗
    reads_ptr P e t -∗
    reads_flag (P ∗ type_flags t flags) (Call (Val api) [e; feature_bit_expr n])
      (feature flags (1 ≪ n)).
  Proof.
    intros Hn Hn' Hshift.
    iIntros "#Hfn #Hread !>" (Φ) "[HP Hflags] HΦ".
    iEval (rewrite /type_flags int_field_storage) in "Hflags".
    iDestruct "Hflags" as (q v) "Hflags".
    iPoseProof (read_feature_bit_storage P e api t flags n q v Hn Hn' Hshift
      with "Hfn Hread") as "#Htest".
    iApply ("Htest" with "[$HP $Hflags]"). iIntros (r Hr) "[HP Hflags]".
    iApply ("HΦ" with "[//] [$HP Hflags]"). rewrite /type_flags int_field_storage. by iExists q,v.
  Qed.
End Features.

Section Sequence.
  Context `{!refinedcG Σ}.

  (* Dictionary subclasses fail immediately. This case needs no permission
     to inspect the sequence table, even if sq_item is populated. *)
  Definition sequence_fields t (item : bool) : iProp Σ :=
    (∃ table target, ⌜item = present target⌝ ∗
       ptr_field t struct__typeobject "tp_as_sequence" table ∗
       nullable_method table struct_sequence "sq_item" target)%I.

  Definition sequence_view p (dict item : bool) : iProp Σ :=
    (∃ t flags, ⌜dict = feature flags dict_subclass⌝ ∗
       object_type p t ∗ type_flags t flags ∗
       if dict then True else sequence_fields t item)%I.

  Lemma read_PySequence_Check api has_feature get_type p dict item :
    fntbl_entry get_type impl_Py_TYPE -∗
    fntbl_entry has_feature impl_PyType_HasFeature -∗
    fntbl_entry api (impl_PySequence_Check has_feature get_type) -∗
    reads_flag (sequence_view p dict item) (call_ptr api p) (negb dict && item).
  Proof.
    iIntros "#Htype #Hfeature #Hfn !>" (Φ) "Hview HΦ".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hview" as (t flags Hdict) "(Hobj & Hflags & Hfields)".
      iDestruct "Hargs" as "[Ha _]".
      iExists (λ v, (a ↦|void*| ∗ Φ v)%I). iSplitL; last first.
      { iIntros (v) "[Ha HΦ]". by iFrame. }
      iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
      rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
      iPoseProof (read_feature_bit _ _ _ t flags 29 ltac:(done) ltac:(done) ltac:(done)
        with "Hfeature Hget") as "#Hdict".
      iApply ("Hdict" with "[$Ha $Hobj $Hflags]"). iIntros (v Hv) "((Ha & Hobj) & Hflags)".
      change (val_to_Z v i32 = Some (bool_to_Z (feature flags dict_subclass))) in Hv.
      rewrite <- Hdict in Hv. iApply (wps_if _ _ _ _ _ _ _ _ Hv).
      destruct dict.
      + iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
        rewrite /subst_stmt /subst_l /subst /=. iApply wps_return.
        iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
        iApply ("HΦ" with "[]"); first done. iExists t, flags. by iFrame.
      + do 2 (iApply wps_goto; [by rewrite lookup_fmap /=|iNext; rewrite /subst_stmt /subst_l /subst /=]).
        wps_bind. iDestruct "Hfields" as (m target ->) "[Htable Hmethod]".
        iPoseProof (read_type_member "tp_as_sequence" get_type a p t m
          ltac:(by eexists) Ha with "Htype") as "#Hread".
        iApply (wp_has_method _ _ _ struct_sequence "sq_item" target _ ltac:(by eexists)
          with "Hread [$Ha $Hobj $Htable] Hmethod"). iIntros "((Ha & Hobj) & Htable) Hmethod".
        iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
        iApply ("HΦ" with "[]"); first by destruct target. iExists t, flags.
        iFrame "Hobj Hflags". iSplit; first done. iExists m, target. by iFrame.
  Qed.
End Sequence.
