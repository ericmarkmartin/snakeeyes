From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers ExceptionFieldsCode ExceptionFieldCell.

Local Open Scope string_scope.

Definition exception_getter f :=
  match f with
  | Args => impl_PyException_GetArgs
  | Trace => impl_PyException_GetTraceback
  | Link ContextLink => impl_PyException_GetContext
  | Link Cause => impl_PyException_GetCause
  end.

Definition exception_temporary f :=
  match f with Trace => "base_self" | _ => exception_member f end.

Section Read.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* The args, cause and context getters all save the field in a
     local and pass it to the appropriate promotion helper. *)
  Lemma wps_exception_saved blocks f (cast retain a tmp p : loc) v Φ :
    has_layout_loc a void* ->
    fntbl_entry cast impl__PyBaseExceptionObject_cast -∗
    a ↦ val_of_loc p -∗ tmp ↦|void*| -∗ exception_cell p f v -∗
    (exception_cell p f v -∗ WP Call (Val retain) [Val v] {{ Φ }}) -∗
    WPs (Val tmp <-{PtrOp}
        use{PtrOp} ((exception_cast cast a) at{struct_baseexception} (exception_member f));
      Return (Call (Val retain) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val tmp))]))
      {{ blocks, local_post a tmp Φ }}.
  Proof.
    iIntros (Ha) "Hcast Ha Htmp Hcell Hnext".
    iAssert (⌜is_Some (val_to_loc v)⌝)%I as %[q Hv].
    { by iDestruct "Hcell" as "(_ & _ & $ & _)". }
    iPoseProof (read_exception_cast cast a p Ha with "Hcast") as "#Hbase".
    wps_bind. iApply (wp_exception_load with "Hbase Ha Hcell"). iIntros "Ha Hcell".
    iApply (wps_store _ _ _ PtrOp with "Htmp"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (Htmp) "Htmp". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    wp_bind. iApply (wp_reference_load _ _ _ _ Htmp Hv with "Htmp"). iIntros "Htmp".
    iApply (wp_cast_loc _ _ q); first done. iNext.
    iApply (wp_wand with "(Hnext Hcell)"). iIntros (r) "Hresult".
    iApply wps_return. iFrame "Hresult".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_reference _ _ _ Htmp Hv with "Htmp").
  Qed.

  (* The traceback getter stores the base pointer instead, then
     evaluates the field access as the argument of _Py_XNewRef. *)
  Lemma wps_traceback_read blocks (cast retain a tmp p : loc) v Φ :
    has_layout_loc a void* ->
    fntbl_entry cast impl__PyBaseExceptionObject_cast -∗
    a ↦ val_of_loc p -∗ tmp ↦|void*| -∗ exception_cell p Trace v -∗
    (exception_cell p Trace v -∗ WP Call (Val retain) [Val v] {{ Φ }}) -∗
    WPs (Val tmp <-{PtrOp} exception_cast cast a;
      Return (Call (Val retain) [@{expr} UnOp (CastOp PtrOp) PtrOp
        (use{PtrOp} ((!{PtrOp} (Val tmp)) at{struct_baseexception} "traceback"))]))
      {{ blocks, local_post a tmp Φ }}.
  Proof.
    iIntros (Ha) "Hcast Ha Htmp Hcell Hnext".
    iAssert (⌜is_Some (val_to_loc v)⌝)%I as %[q Hv].
    { by iDestruct "Hcell" as "(_ & _ & $ & _)". }
    iPoseProof (read_exception_cast cast a p Ha with "Hcast") as "#Hbase".
    wps_bind. iApply ("Hbase" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Htmp"); first apply val_of_loc_n_length.
    iIntros (Htmp) "Htmp". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local tmp p Htmp) as "#Hlocal".
    set access := (use{PtrOp} ((!{PtrOp} (Val tmp)) at{struct_baseexception} "traceback"))%E.
    wp_bind. subst access.
    iApply (wp_exception_load with "Hlocal Htmp Hcell"). iIntros "Htmp Hcell".
    iApply (wp_cast_loc _ _ q); first done. iNext.
    iApply (wp_wand with "(Hnext Hcell)"). iIntros (r) "Hresult".
    iApply wps_return. iFrame "Hresult".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Htmp").
  Qed.

  Theorem wp_exception_getter f api cast (retain p : loc) v Φ :
    fntbl_entry api (exception_getter f cast retain) -∗
    fntbl_entry cast impl__PyBaseExceptionObject_cast -∗ exception_cell p f v -∗
    (exception_cell p f v -∗ WP Call (Val retain) [Val v] {{ Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn Hcast Hcell Hnext".
    iApply (wp_one_local "self" (exception_temporary f) with "Hfn");
      [by destruct f as [| |[]]|by destruct f as [| |[]]|by destruct f as [| |[]]|].
    iIntros (a tmp Ha) "Ha Htmp".
    destruct f as [| |[]];
      iApply wps_goto; try by rewrite /local_blocks lookup_fmap /=.
    all: iNext; rewrite /subst_stmt /subst_l /subst /=.
    all: first [iApply (wps_exception_saved _ _ _ _ _ _ _ _ _ Ha with "Hcast Ha Htmp Hcell Hnext")
               |iApply (wps_traceback_read _ _ _ _ _ _ _ _ Ha with "Hcast Ha Htmp Hcell Hnext")].
  Qed.
End Read.
