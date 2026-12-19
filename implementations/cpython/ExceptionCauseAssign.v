From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields ExceptionFieldsCode ExceptionFieldCell
  ExceptionSuppression ExceptionExchange.

Local Open Scope string_scope.

Definition cause_blocks cast dec a b old dst base :=
  subst_stmt [("self", val_of_loc a); ("cause", val_of_loc b);
    ("_tmp_old_dst", val_of_loc old); ("_tmp_dst_ptr", val_of_loc dst);
    ("base_self", val_of_loc base)] <$> f_code (impl_PyException_SetCause dec cast).

Section Assignment.
  Context `{!refinedcG Σ}.

  Definition cause_post a b old dst base (Φ : val -> iProp Σ) r :=
    (a ↦|void*| ∗ b ↦|void*| ∗ old ↦|void*| ∗ dst ↦|void*| ∗ base ↦|void*| ∗ Φ r)%I.

  (* The cast result is evaluated once and saved on the stack.
     Release sees both writes, including the updated suppression bit. *)
  Lemma wps_set_cause cast (dec : loc) a b old dst base p v prior flag Φ :
    has_layout_loc a void* -> has_layout_loc b void* -> is_Some (val_to_loc v) ->
    fntbl_entry cast impl__PyBaseExceptionObject_cast -∗
    a ↦ val_of_loc p -∗ b ↦ v -∗ old ↦|void*| -∗ dst ↦|void*| -∗ base ↦|void*| -∗
    exception_cell p (Link Cause) prior -∗ suppression_byte p flag -∗
    (exception_cell p (Link Cause) v -∗ suppression_byte p true -∗
      WP Call (Val dec) [Val prior] {{ _, Φ VOID }}) -∗
    WPs Goto "#0" {{ cause_blocks cast dec a b old dst base, cause_post a b old dst base Φ }}.
  Proof.
    iIntros (Ha Hb Hv) "Hcast Ha Hb Ho Hd Hbase Hcell Hflag Hrelease".
    iAssert (loc_in_bounds p (ly_size struct_baseexception)) as "#Hp".
    { by iDestruct "Hcell" as "[$ _]". }
    iPoseProof (read_exception_cast cast a p Ha with "Hcast") as "#Hcastread".
    iApply (wps_goto _ _ _ (Val base <-{PtrOp} exception_cast cast a;
      mark_suppression base (Goto "#2"))%E); first done.
    iNext. wps_bind. iApply ("Hcastread" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hbase"); first apply val_of_loc_n_length.
    iIntros (Hbase) "Hbase".
    iApply (wps_mark_suppression _ _ _ _ _ _ Hbase with "Hp Hbase Hflag").
    iIntros "Hbase Hflag".
    iPoseProof (read_local base p Hbase) as "#Hlocal".
    iApply (wps_goto _ _ _ (exception_exchange (use{PtrOp} (Val base))%E (Link Cause)
      dst old b dec (Goto "#1"))); first done.
    iNext. iApply (wps_exception_exchange _ _ _ _ _ _ _ _ _ _ _ _ _ (Φ VOID) Hb Hv
      with "Hlocal Hbase Hd Ho Hb Hcell [Hrelease Hflag]").
    { iIntros "Hcell". by iApply ("Hrelease" with "Hcell Hflag"). }
    iIntros "Hbase Hd Ho Hb Hout".
    iApply (wps_goto _ _ _ (if{IntOp i32, None}: i2v 0 i32 then Goto "#2" else Goto "#3")%E); first done.
    iNext. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply (wps_goto _ _ _ (Return (Val VOID))); first done.
    iNext. iApply wps_return. iFrame "Hout Hb Hd Ho".
    iSplitL "Ha"; by iApply forget_pointer.
  Qed.

  Theorem wp_cause_assignment api cast dec p v prior flag (Φ : val -> iProp Σ) :
    is_Some (val_to_loc v) ->
    fntbl_entry api (impl_PyException_SetCause dec cast) -∗
    fntbl_entry cast impl__PyBaseExceptionObject_cast -∗
    exception_cell p (Link Cause) prior -∗ suppression_byte p flag -∗
    (exception_cell p (Link Cause) v -∗ suppression_byte p true -∗
      WP Call (Val dec) [Val prior] {{ _, Φ VOID }}) -∗
    WP Call (Val api) [Val p; Val v] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hcast Hcell Hflag Hrelease".
    iApply (wp_call (val_of_loc api) [val_of_loc p; v] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_loc_length _ Hv). constructor.
    - iNext. iIntros (ls locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|old [|dst [|base [|? ?]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Hself Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Ho & Hd & Hbase & _)".
      iExists (cause_post a b old dst base Φ). iSplitL; last first.
      { iIntros (r) "(Ha & Hb & Ho & Hd & Hbase & Hresult)". by iFrame. }
      by iApply (wps_set_cause _ _ _ _ _ _ _ _ _ _ _ _ Hself Hb Hv
        with "Hcast Ha Hb Ho Hd Hbase Hcell Hflag Hrelease").
  Qed.
End Assignment.
