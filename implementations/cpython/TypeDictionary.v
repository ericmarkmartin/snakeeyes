From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Branch Stack StackPair.
From SnakeEyes.CPython Require Import Fields Probe SequenceCheck TruthOps Thread GCInterpreter
  GCTrackCode HashCode.

Local Open Scope string_scope.

Record dict_env := DictEnv {
  current_interp : loc;
  static_type_state : loc;
  lookup_dict : loc;
  type_get_dict : loc
}.

Definition lookup_dict_body env :=
  impl_lookup_tp_dict (current_interp env) (static_type_state env).

Lemma dictionary_layout :
  ly_size struct__typeobject = 416%nat /\ ly_size struct_managed_type = 48%nat /\
  offset_of (sl_members struct__typeobject) "tp_hash" = Some 120%nat /\
  offset_of (sl_members struct__typeobject) "tp_flags" = Some 168%nat /\
  offset_of (sl_members struct__typeobject) "tp_dict" = Some 264%nat /\
  offset_of (sl_members struct_managed_type) "tp_dict" = Some 24%nat.
Proof. done. Qed.

Definition managed_test (a : loc) :=
  BinOp AndOp (IntOp u64) (IntOp u64)
    (use{IntOp u64} ((use{PtrOp} (Val a)) at{struct__typeobject} "tp_flags"))%E
    (UnOp (CastOp (IntOp u64)) (IntOp i32)
      (BinOp ShlOp (IntOp i32) (IntOp i32) (Val (i2v 1 i32)) (Val (i2v 1 i32)))).

Ltac dictionary_jump :=
  iApply wps_goto; [by rewrite /pair_local_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Dictionary.
  Context `{!refinedcG Σ}.

  Definition dictionary_flags t flags := int_field t struct__typeobject "tp_flags" u64 flags.

  (* Managed static types store a distinct dictionary in each interpreter.
     P and Q retain the resources of the two lookup operations. *)
  Definition dictionary_source env t flags dict : iProp Σ :=
    (if feature flags 2 then
       ∃ interp state P Q, P ∗ Q ∗ reads_ptr P (Call (Val (current_interp env)) []) interp ∗
         reads_ptr Q (call_pair (static_type_state env) interp t) state ∗
         ptr_field state struct_managed_type "tp_dict" dict
     else ptr_field t struct__typeobject "tp_dict" dict)%I.

  Definition dictionary_fields env t dict :=
    (∃ flags, dictionary_flags t flags ∗ dictionary_source env t flags dict)%I.

  Lemma read_current_interp api f tls t interp :
    fntbl_entry api (impl__PyInterpreterState_GET f) -∗
    fntbl_entry f (impl__PyThreadState_GET tls) -∗
    reads_ptr (thread_cell tls t ∗ interpreter_field t interp) (Call (Val api) []) interp.
  Proof.
    iIntros "#Hapi #Hget !>" (Φ) "[Htls Hinterp] Hnext".
    iPoseProof (wp__PyInterpreterState_GET with "Hapi Hget Htls Hinterp") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(-> & Htls & Hinterp)".
    by iApply ("Hnext" with "[$Htls $Hinterp]").
  Qed.

  Lemma wp_managed_test a t flags (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> a ↦ val_of_loc t -∗ dictionary_flags t flags -∗
    (∀ v, ⌜val_to_Z v u64 = Some (Z.land flags 2)⌝ -∗
      a ↦ val_of_loc t -∗ dictionary_flags t flags -∗ Φ v) -∗
    WP managed_test a {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha Hflags Hnext". rewrite /managed_test. iApply wp_left_operand.
    iPoseProof (read_local a t Ha) as "#Hlocal".
    iApply (read_int_field _ _ _ struct__typeobject "tp_flags" u64 flags _
      ltac:(by eexists) with "Hlocal Ha Hflags"). iIntros (v Hv) "Ha Hflags".
    iApply wp_right_operand. iApply wp_operand.
    iApply (wp_int_arithop _ _ _ _ 1 1 2); [done|done|done|done|]. iIntros (u Hu). iNext.
    iApply (wp_integer_cast _ _ 2); [by eapply val_to_of_Z|done|]. iIntros (z Hz).
    iApply (wp_int_arithop _ _ _ _ flags 2 (Z.land flags 2)); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply ("Hnext" with "[] Ha Hflags"). iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma wp_dictionary_frame env t (Φ : val -> iProp Σ) :
    fntbl_entry (lookup_dict env) (lookup_dict_body env) -∗
    (∀ a b c, ⌜has_layout_loc a void*⌝ -∗
      a ↦ val_of_loc t -∗ b ↦|void*| -∗ c ↦|void*| -∗
      WPs Goto "#0" {{ pair_local_blocks (lookup_dict_body env) "self" "interp" "state" a b c,
        λ v, a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ Φ v }}) -∗
    WP call_ptr (lookup_dict env) t {{ Φ }}.
  Proof.
    iIntros "Hapi Hnext".
    iApply (wp_call (val_of_loc (lookup_dict env)) [val_of_loc t] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|c [|? ?]]]; try discriminate. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hb & Hc & _)".
      iExists (λ r, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ Φ r)%I). iSplitL.
      + by iApply ("Hnext" with "[] Ha Hb Hc").
      + iIntros (r) "(Ha & Hb & Hc & Hpost)". by iFrame.
  Qed.

  Lemma read_lookup_dict env t dict :
    fntbl_entry (lookup_dict env) (lookup_dict_body env) -∗
    reads_ptr (dictionary_fields env t dict) (call_ptr (lookup_dict env) t) dict.
  Proof.
    iIntros "#Hfn !>" (Φ) "Hfields Hnext".
    iDestruct "Hfields" as (flags) "[Hflags Hsource]".
    iApply (wp_dictionary_frame with "Hfn").
    iIntros (a b c Ha) "Ha Hb Hc". dictionary_jump. wps_bind.
    iApply (wp_managed_test _ _ _ _ Ha with "Ha Hflags"). iIntros (v Hv) "Ha Hflags".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    fold (feature flags 2). rewrite /dictionary_source. destruct (feature flags 2) eqn:Hmanaged.
    - dictionary_jump. iDestruct "Hsource" as (interp state P Q) "(HP & HQ & #Hget & #Hlookup & Hcell)".
      wps_bind. iApply ("Hget" with "HP"). iIntros "HP".
      iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
      iIntros (Hb) "Hb". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply ("Hlookup" with "HQ"). iIntros "HQ".
      iApply (wps_store _ _ _ PtrOp with "Hc"); first apply val_of_loc_n_length.
      iIntros (Hc) "Hc". wps_bind.
      iPoseProof (read_local c state Hc) as "#Hstate".
      iPoseProof (read_field _ _ _ struct_managed_type "tp_dict" dict ltac:(by eexists)
        with "Hstate") as "#Hread".
      iApply ("Hread" with "[$Hc $Hcell]"). iIntros "[Hc Hcell]". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iFrame "Ha Hb Hc". iApply "Hnext". iExists flags. iFrame "Hflags".
      rewrite /dictionary_source Hmanaged. iExists interp, state, P, Q. by iFrame "Hget Hlookup ∗".
    - dictionary_jump. dictionary_jump. wps_bind.
      iPoseProof (read_local a t Ha) as "#Hself".
      iPoseProof (read_field _ _ _ struct__typeobject "tp_dict" dict ltac:(by eexists)
        with "Hself") as "#Hread".
      iApply ("Hread" with "[$Ha $Hsource]"). iIntros "[Ha Hsource]". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iFrame "Ha Hb Hc". iApply "Hnext". iExists flags. iFrame "Hflags".
      by rewrite /dictionary_source Hmanaged.
  Qed.

  Definition dictionary_code env : iProp Σ :=
    (fntbl_entry (lookup_dict env) (lookup_dict_body env) ∗
     fntbl_entry (type_get_dict env) (impl__PyType_GetDict (lookup_dict env)))%I.

  Lemma read_type_dict env t dict :
    dictionary_code env -∗
    reads_ptr (dictionary_fields env t dict) (call_ptr (type_get_dict env) t) dict.
  Proof.
    iIntros "[#Hlookup #Hapi] !>" (Φ) "Hfields Hnext".
    iApply (wp_unary with "Hapi"). iIntros (a Q Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (read_lookup_dict env t dict with "Hlookup") as "#Hread".
    iApply ("Hread" with "Hfields"). iIntros "Hfields". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha"). by iApply "Hnext".
  Qed.

  Definition ready_fields env t ready : iProp Σ :=
    (∃ dict, ⌜ready = bool_decide (dict ≠ NULL_loc)⌝ ∗
      □ wp_if_precond dict ∗ dictionary_fields env t dict)%I.

  Lemma read_type_ready env api t ready :
    fntbl_entry api (impl__PyType_IsReady (type_get_dict env)) -∗ dictionary_code env -∗
    reads_flag (ready_fields env t ready) (call_ptr api t) ready.
  Proof.
    iIntros "#Hapi #Hdict !>" (Φ) "Hfields Hnext".
    iDestruct "Hfields" as (dict ->) "[#Hvalid Hfields]".
    iApply (wp_unary with "Hapi"). iIntros (a Q Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_left_operand.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (read_type_dict env t dict with "Hdict") as "#Hread".
    iApply ("Hread" with "Hfields"). iIntros "Hfields".
    iApply (wp_not_null with "Hvalid"). iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iApply ("Hnext" with "[] [Hfields]"); first by rewrite i2v_bool_Some.
    iExists dict. by iFrame "Hvalid ∗".
  Qed.
End Dictionary.
