From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers ExceptionFieldsCode ExceptionFieldCell
  ExceptionExchange.

Local Open Scope string_scope.

(* SetArgs retains its input first. SetContext steals its input.
   Both then execute the same Py_XSETREF and return void. *)
Definition assignment_field (inc : option loc) :=
  match inc with Some _ => Args | None => Link ContextLink end.

Definition assignment_body inc cast dec :=
  match inc with
  | Some retain => impl_PyException_SetArgs retain dec cast
  | None => impl_PyException_SetContext dec cast
  end.

Definition assignment_blocks inc cast dec a b old dst :=
  subst_stmt [("self", val_of_loc a); (exception_member (assignment_field inc), val_of_loc b);
    ("_tmp_old_dst", val_of_loc old); ("_tmp_dst_ptr", val_of_loc dst)]
    <$> f_code (assignment_body inc cast dec).

Section Assignment.
  Context `{!refinedcG Σ}.

  Definition assignment_input p f v (dec : loc) (Q : iProp Σ) :=
    (∃ prior, exception_cell p f prior ∗
      (exception_cell p f v -∗ WP Call (Val dec) [Val prior] {{ _, Q }}))%I.

  Definition assignment_step inc p v dec Q :=
    let ready := assignment_input p (assignment_field inc) v dec Q in
    match inc with
    | Some retain => WP Call (Val retain) [Val v] {{ _, ready }}
    | None => ready
    end%I.

  Definition assignment_post a b old dst (Φ : val -> iProp Σ) r :=
    (a ↦|void*| ∗ b ↦|void*| ∗ old ↦|void*| ∗ dst ↦|void*| ∗ Φ r)%I.

  Lemma wps_assignment_finish inc cast dec a b old dst p v Φ :
    has_layout_loc a void* -> has_layout_loc b void* -> is_Some (val_to_loc v) ->
    fntbl_entry cast impl__PyBaseExceptionObject_cast -∗
    a ↦ val_of_loc p -∗ b ↦ v -∗ old ↦|void*| -∗ dst ↦|void*| -∗
    assignment_input p (assignment_field inc) v dec (Φ VOID) -∗
    WPs Goto "#2" {{ assignment_blocks inc cast dec a b old dst, assignment_post a b old dst Φ }}.
  Proof.
    iIntros (Ha Hb Hv) "Hcast Ha Hb Ho Hd Hready".
    iDestruct "Hready" as (prior) "[Hcell Hrelease]".
    iPoseProof (read_exception_cast cast a p Ha with "Hcast") as "#Hbase".
    iApply (wps_goto _ _ _ (exception_exchange (exception_cast cast a) (assignment_field inc)
        dst old b dec (Goto "#1"))); first by destruct inc.
    iNext. iApply (wps_exception_exchange _ _ _ _ _ _ _ _ _ _ _ _ _ (Φ VOID) Hb Hv
      with "Hbase Ha Hd Ho Hb Hcell Hrelease").
    iIntros "Ha Hd Ho Hb Hout".
    iApply (wps_goto _ _ _ (if{IntOp i32, None}: i2v 0 i32 then Goto "#2" else Goto "#3")%E); first by destruct inc.
    iNext. iApply (wps_if _ _ _ _ _ _ _ 0); first done. iApply (wps_goto _ _ _ (Return (Val VOID))); first by destruct inc.
    iNext. iApply wps_return. iFrame "Hout Hb Hd Ho". by iApply (forget_pointer with "Ha").
  Qed.

  Lemma wp_exception_assignment inc api cast dec p v (Φ : val -> iProp Σ) :
    is_Some (val_to_loc v) ->
    fntbl_entry api (assignment_body inc cast dec) -∗
    fntbl_entry cast impl__PyBaseExceptionObject_cast -∗ assignment_step inc p v dec (Φ VOID) -∗
    WP Call (Val api) [Val p; Val v] {{ Φ }}.
  Proof.
    iIntros ([q Hv]) "Hfn Hcast Hstep".
    have Ha : f_args (assignment_body inc cast dec) =
      [("self", void*); (exception_member (assignment_field inc), void*)] by destruct inc.
    have Htmp : f_local_vars (assignment_body inc cast dec) =
      [("_tmp_old_dst", void*); ("_tmp_dst_ptr", void*)] by destruct inc.
    have Hinit : f_init (assignment_body inc cast dec) = "#0" by destruct inc.
    iApply (wp_call (val_of_loc api) [val_of_loc p; v] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Ha. constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_loc_length _ (ex_intro _ _ Hv)). constructor.
    - rewrite Ha Htmp Hinit. iNext. iIntros (ls locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|old [|dst [|? ?]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Hself Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Ho & Hd & _)".
      iExists (assignment_post a b old dst Φ). iSplitL; last first.
      { iIntros (r) "(Ha & Hb & Ho & Hd & Hresult)". by iFrame. }
      destruct inc as [retain|].
      + iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
        rewrite /subst_stmt /subst_l /subst /=. wps_bind.
        iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
        iApply (wp_reference_load _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
        iApply (wp_cast_loc _ _ q); first done. iNext.
        iApply (wp_wand with "Hstep"). iIntros (r) "Hready".
        iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
        by iApply (wps_assignment_finish (Some retain) _ _ _ _ _ _ _ _ _ Hself Hb
          (ex_intro _ _ Hv) with "Hcast Ha Hb Ho Hd Hready").
      + iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
        by iApply (wps_assignment_finish None _ _ _ _ _ _ _ _ _ Hself Hb
          (ex_intro _ _ Hv) with "Hcast Ha Hb Ho Hd Hstep").
  Qed.
End Assignment.
