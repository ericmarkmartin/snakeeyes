From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Unary CString Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthOps Probe TypeChecks TypeName GetIterCode.

Local Open Scope string_scope.

Record type_error_symbols := {
  te_class : loc;
  te_type : loc;
  te_report : loc
}.

Definition type_error_body e := impl_type_error (te_class e) (te_type e) (te_report e).

Lemma getiter_layouts :
  ly_size struct__object = 16%nat /\ ly_size struct__typeobject = 416%nat /\
  ly_size struct_asynchronous = 32%nat /\
  offset_of (sl_members struct__object) "ob_type" = Some 8%nat /\
  offset_of (sl_members struct__typeobject) "tp_name" = Some 24%nat /\
  offset_of (sl_members struct__typeobject) "tp_as_async" = Some 80%nat /\
  offset_of (sl_members struct__typeobject) "tp_iter" = Some 216%nat /\
  offset_of (sl_members struct_asynchronous) "am_aiter" = Some 8%nat.
Proof. done. Qed.

Section TypeError.
  Context `{!refinedcG Σ}.

  (* Common resources for a PyErr_Format call with exactly one type
     name. Q can describe either a fresh or a replacement exception. *)
  Definition type_error_fields e msg bytes p (Q : iProp Σ) : iProp Σ :=
    (∃ q exc t name text, ⌜has_layout_loc (te_class e) void*⌝ ∗
      te_class e ↦{q} val_of_loc exc ∗ object_type p t ∗
      ptr_field t struct__typeobject "tp_name" name ∗ cstring name text ∗ cstring msg bytes ∗
      (te_class e ↦{q} val_of_loc exc -∗ object_type p t -∗
        ptr_field t struct__typeobject "tp_name" name -∗ cstring name text -∗ cstring msg bytes -∗
        WP Call (Val (te_report e)) [Val exc; Val msg; Val name] {{ _, Q }}))%I.

  Lemma wp_type_error api e msg bytes p Q :
    fntbl_entry api (type_error_body e) -∗ fntbl_entry (te_type e) impl_Py_TYPE -∗
    type_error_fields e msg bytes p Q -∗
    WP call_pair api msg p {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ Q }}.
  Proof.
    iIntros "Hfn #Htype Hfields".
    iDestruct "Hfields" as (q exc t name text Hcell)
      "(Hcell & Hobj & Hname & Htext & Hmsg & Hcall)".
    iApply (wp_type_pair_named "msg" "obj" with "Hfn"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb".
    iApply wps_goto; [reflexivity|iNext]. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (read_receiver_type _ b p t Hb with "Htype") as "#Hread".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_name" name ltac:(by eexists)
      with "Hread") as "#Hfield".
    iApply ("Hfield" with "[$Hb $Hobj $Hname]"). iIntros "[[Hb Hobj] Hname]".
    iApply (wp_wand with "(Hcall Hcell Hobj Hname Htext Hmsg)"). iIntros (ignored) "HQ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    iApply wps_return. iFrame "HQ". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    iPureIntro. apply val_to_of_loc.
  Qed.

  Definition type_error_expr e msg a :=
    type_name_call (te_report e) (te_class e) msg struct__typeobject
      (receiver_type (te_type e) a).

  (* The failed iterator validation path uses the same formatting call
     inline, with the message supplied by a global array. *)
  Lemma wp_type_error_expr e msg bytes a p Q :
    has_layout_loc a void* -> fntbl_entry (te_type e) impl_Py_TYPE -∗
    a ↦ val_of_loc p -∗ type_error_fields e msg bytes p Q -∗
    WP type_error_expr e msg a {{ _, a ↦ val_of_loc p ∗ Q }}.
  Proof.
    iIntros (Ha) "#Htype Ha Hfields".
    iDestruct "Hfields" as (q exc t name text Hcell)
      "(Hcell & Hobj & Hname & Htext & Hmsg & Hcall)".
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hread".
    iApply (wp_type_name_call _ _ _ struct__typeobject _ _ _ _ _ _ _ ltac:(by eexists) Hcell
      with "Hread [$Ha $Hobj] Hcell Hname"). iIntros "[Ha Hobj] Hcell Hname".
    iApply (wp_wand with "(Hcall Hcell Hobj Hname Htext Hmsg)"). by iIntros (v) "$".
  Qed.
End TypeError.
