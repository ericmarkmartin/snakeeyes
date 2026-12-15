From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BufferLayout BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract BufferAccess.
From SnakeEyes.CAPI Require Import Branch Stack CString Errors BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe BufferCode BufferRequest
  BufferMethods BufferGetFrame.

Local Open Scope string_scope.

Definition bytes_required :=
  abstract_bytes "a bytes-like object is required, not '%.100s'".

Definition no_buffer_call env frame :=
  Call (Val (get_type_error env)) [
    (use{PtrOp} (Val (get_type_cell env)))%E;
    AddrOf (Val (get_format env));
    (use{PtrOp} ((receiver_type (get_type env) (get_object frame)) at{struct__typeobject} "tp_name"))%E
  ].

Section Acquire.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : access_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* This adapter is specific to the original one-string PyErr_Format
     call. Its obligation includes the borrowed type name, global
     exception cell and exact format literal. *)
  Definition no_buffer_spec env : iProp Σ :=
    (□ ∀ h x w, ⌜get_slot m w x = None⌝ -∗ receiver h x -∗ runtime w None -∗
      ∃ t name exc q bytes, ⌜has_layout_loc (get_type_cell env) void*⌝ ∗
        get_type_cell env ↦{q} val_of_loc exc ∗ object_type h t ∗
        ptr_field t struct__typeobject "tp_name" name ∗
        cstring name bytes ∗ cstring (get_format env) bytes_required ∗
        (get_type_cell env ↦{q} val_of_loc exc -∗ object_type h t -∗
          ptr_field t struct__typeobject "tp_name" name -∗
          cstring name bytes -∗ cstring (get_format env) bytes_required -∗
          WP Call (Val (get_type_error env)) [Val exc;Val (get_format env);Val name]
            {{ _, ∃ e after, ⌜buffer_failure m NoBuffer w e after⌝ ∗
              receiver h x ∗ runtime after (Some e) }}))%I.

  Lemma wp_no_buffer env frame h p v x w :
    get_layout frame -> get_slot m w x = None ->
    fntbl_entry (get_type env) impl_Py_TYPE -∗ no_buffer_spec env -∗
    get_stack frame h p v -∗ receiver h x -∗ runtime w None -∗
    WP no_buffer_call env frame {{ _,
       ∃ e after, ⌜buffer_failure m NoBuffer w e after⌝ ∗
         get_stack frame h p v ∗ receiver h x ∗ runtime after (Some e) }}.
  Proof.
    iIntros ([Ha _] Hnone) "#Htype #Herr [Ha Hrest] Hh Hw".
    iDestruct ("Herr" $! h x w with "[] Hh Hw") as
      (t name exc q bytes Hcell) "(Hcell & Hobj & Hname & Hbytes & Hfmt & Hcall)"; first done.
    iPoseProof (read_receiver_type _ _ h t Ha with "Htype") as "#Hget".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_name" name
       ltac:(by eexists) with "Hget") as "#Hread".
    rewrite /no_buffer_call. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc /AddrOf. iApply @wp_value.
    iApply ("Hread" with "[$Ha $Hobj $Hname]"). iIntros "[[Ha Hobj] Hname]".
    iApply (wp_wand with "(Hcall Hcell Hobj Hname Hbytes Hfmt)").
    iIntros (u) "H". iDestruct "H" as (e after Hfail) "[Hh Hw]".
    iExists e, after. by iFrame.
  Qed.

  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Variable locate : K -> addr.

  Local Notation fields := (view_fields address start auxiliary).

  Definition get_methods : iProp Σ :=
    (□ ∀ h x w, receiver h x -∗ runtime w None -∗
      buffer_loan h "bf_getbuffer" (locate <$> get_slot m w x) (receiver h x ∗ runtime w None))%I.

  (* The hook produces an export for the actual owner. The caller's
     argument can be a different object. *)
  Definition get_calls : iProp Σ :=
    (□ ∀ k h p v x flags w, ⌜get_slot m w x = Some k ∧ bad_flags flags = false ∧ int_value v flags⌝ -∗
      receiver h x -∗ view_space p -∗ runtime w None -∗
      WP get_call (fn_loc (locate k)) (h,p,v) {{ r, ∃ out after,
        ⌜get_effect m k x flags w out after ∧
          val_to_Z r i32 = Some (encode_result (λ _, 0%Z) (-1) out).1⌝ ∗
        receiver h x ∗ runtime after (pending_error out) ∗
        match out with
        | Returned i => ⌜satisfies flags (contents i)⌝ ∗ active fields ticket p i
        | Raised _ => view_space p
        end }} )%I.

  Definition get_dependencies env : iProp Σ :=
    (fntbl_entry (get_type env) impl_Py_TYPE ∗
     bad_request_spec runtime (buffer_failure m BadFlags) (get_bad env) (get_filename env) 430 ∗
     no_buffer_spec env ∗ get_methods ∗ get_calls)%I.

  Local Definition get_final h p x flags w r : iProp Σ :=
    (∃ out, ⌜val_to_Z r i32 = Some (encode_result (λ _, 0%Z) (-1) out).1⌝ ∗
       receiver h x ∗ acquisition_post m runtime view_space fields ticket p x flags w out)%I.

  Lemma wp_get_callback k h p v x flags w :
    get_slot m w x = Some k -> bad_flags flags = false -> int_value v flags ->
    get_calls -∗ receiver h x -∗ view_space p -∗ runtime w None -∗
    WP get_call (fn_loc (locate k)) (h,p,v) {{ r,
      ⌜is_Some (val_to_Z r i32)⌝ ∗ get_final h p x flags w r }}.
  Proof.
    iIntros (Hk Hflags Hv) "#Hcalls Hh Hp Hw".
    iApply (wp_wand with "(Hcalls [] Hh Hp Hw)"); first by iPureIntro; repeat split.
    iIntros (r) "H". iDestruct "H" as (out after [Heffect Hr]) "(Hh & Hw & Hout)".
    iSplit; first by iPureIntro; eexists.
    iExists out. iFrame "Hh". iSplit; first done. iExists after.
    rewrite /acquire Hflags Hk. destruct out.
    - iDestruct "Hout" as "[%Hok Hactive]". by iFrame.
    - by iFrame.
  Qed.

  Lemma wps_get_missing env frame h p v x flags w :
    get_layout frame -> int_value v flags -> bad_flags flags = false -> get_slot m w x = None ->
    fntbl_entry (get_type env) impl_Py_TYPE -∗ no_buffer_spec env -∗
    get_stack frame h p v -∗ receiver h x -∗ view_space p -∗ runtime w None -∗
    WPs Goto "#3" {{ get_blocks env frame, get_post frame (get_final h p x flags w) }}.
  Proof.
    iIntros (Hl Hv Hflags Hnone) "#Htype #Hmissing Hstack Hh Hp Hw".
    get_jump.
    iApply (wps_raise_status (λ w e, (get_stack frame h p v ∗ receiver h x ∗ runtime w e)%I)
      _ _ _ (buffer_failure m NoBuffer w) with "[-Hp]").
    { by iApply (wp_no_buffer _ _ _ _ _ _ _ Hl Hnone with "Htype Hmissing Hstack Hh Hw"). }
    iIntros (e after Herr) "(Hstack & Hh & Hw)".
    iApply (finish_get _ _ _ _ _ _ _ Hl Hv with "Hstack").
    iExists (Raised e). iFrame "Hh". iSplit; first done. iExists after. iFrame "Hw Hp".
    iPureIntro. rewrite /acquire Hflags Hnone. split; last done. by exists e.
  Qed.

  Theorem wp_PyObject_GetBuffer env api :
    fntbl_entry api (get_body env) -∗ get_dependencies env -∗
    acquire_api m runtime receiver address start auxiliary ticket api.
  Proof.
    iIntros "#Hapi (#Htype & #Hbad & #Hmissing & #Hmethods & #Hcalls) !>" (h p v x flags w Hv)
      "Hh Hp Hw".
    iApply (wp_get_frame env api h p v flags (get_final h p x flags w) Hv with "Hapi").
    iIntros (frame Hl) "Hstack".
    iApply (wps_get_flags _ _ _ _ _ _ _ Hl Hv with "Hstack"). iIntros "Hstack".
    destruct (bad_flags flags) eqn:Hflags.
    - get_jump. iApply (wps_bad_request with "Hbad Hw").
      iIntros (e after Herr) "Hw".
      iApply (finish_get _ _ _ _ _ _ _ Hl Hv with "Hstack").
      iExists (Raised e). iFrame "Hh". iSplit; first done. iExists after. iFrame "Hw Hp".
      iPureIntro. rewrite /acquire Hflags. split; last done. by exists e.
    - iApply (wps_select_get _ _ _ _ _ _ _ _ _ Hl Hv with "Htype Hstack (Hmethods Hh Hw)").
      iIntros "[Hh Hw]". destruct (get_slot m w x) as [k|] eqn:Hslot.
      + by iApply (wp_get_callback _ _ _ _ _ _ _ Hslot Hflags Hv with "Hcalls Hh Hp Hw").
      + iIntros "Hstack". by iApply (wps_get_missing _ _ _ _ _ _ _ _ Hl Hv Hflags Hslot
          with "Htype Hmissing Hstack Hh Hp Hw").
  Qed.
End Acquire.
