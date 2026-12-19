From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import CString Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe BufferRequest VectorFields
  PackedCallCode PackedCallFrame.

Local Open Scope string_scope.

Definition pk_text := abstract_bytes "'%.200s' object does not support vectorcall".

Definition pk_error_expr env e f :=
  Call (Val (pk_report e)) [(use{PtrOp} (Val (pk_thread f)))%E;
    (use{PtrOp} (Val (pk_type_error e)))%E; AddrOf (Val (pk_format e));
    (use{PtrOp} ((LValue (receiver_type (vc_type env) (pk_callable f)))
      at{struct__typeobject} "tp_name"))%E].

Section Error.
  Context `{!refinedcG Σ}.

  Definition pk_error_fields e p typ exc name :=
    (object_type p typ ∗ ptr_field typ struct__typeobject "tp_name" name ∗
     ⌜has_layout_loc (pk_type_error e) void*⌝ ∗
     ∃ q fmt s bytes, pk_type_error e ↦{q} val_of_loc exc ∗
       cstring_fraction (pk_format e) fmt pk_text ∗ cstring_fraction name s bytes)%I.

  (* Both rejection sites reread the receiver's type and use its current
     name. The caller supplies the effect of the formatter on the indicator. *)
  Definition pk_error e t p (Φ : val -> iProp Σ) :=
    (∃ typ exc name, pk_error_fields e p typ exc name ∗
       (pk_error_fields e p typ exc name -∗
        WP Call (Val (pk_report e)) [Val (val_of_loc t); Val exc; Val (pk_format e); Val name]
          {{ _, Φ (val_of_loc NULL_loc) }}))%I.

  Lemma wps_pk_error env e f t p a k Φ :
    pk_layout f ->
    fntbl_entry (vc_type env) VectorCallCode.impl_Py_TYPE -∗
    pk_params f p a k -∗ pk_vector f ↦|void*| -∗ pk_thread f ↦ val_of_loc t -∗
    pk_offset f ↦|it_layout i64| -∗ pk_error e t p Φ -∗
    WPs (expr: pk_error_expr env e f; Return (Val NULL_loc)) {{ pk_blocks env e f, pk_post f Φ }}.
  Proof.
    iIntros (Hl) "#Htype (Hp & Ha & Hk) Hfn Ht Hoff (%typ & %exc & %name & Hfields & Hcall)".
    pose proof Hl as (Hp & _ & _ & _ & Ht).
    iDestruct "Hfields" as "(Hobj & Hfield & %Hcell & %q & %fmt & %s & %bytes & Hcell & Hfmt & Hbytes)".
    rewrite /pk_error_expr /AddrOf. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc. iApply @wp_value.
    iPoseProof (read_receiver_type _ _ p typ Hp with "Htype") as "#Hread".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_name" name ltac:(by eexists)
      with "Hread") as "#Hname".
    iApply ("Hname" with "[$Hp $Hobj $Hfield]"). iIntros "[[Hp Hobj] Hfield]".
    iApply (wp_wand with "(Hcall [Hobj Hfield Hcell Hfmt Hbytes])").
    { by iFrame. }
    iIntros (v) "Hout". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply wps_return. by iApply (pk_close f t p a k Φ _ Hl with "[$Hp $Ha $Hk] Hfn Ht Hoff Hout").
  Qed.
End Error.
