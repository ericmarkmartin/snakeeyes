From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCode ReferenceCounts ReleaseCounts
  BufferCode BufferRequest BufferGetFrame BufferGet BufferFillFrame BufferFillOwner
  BufferValidFill BytesViewRow ByteArrayViewCode ByteArrayGetFrame ByteArrayFill ByteArrayGet
  ByteArrayHeap ByteArrayRuntime ByteArrayRegister.

Record array_get_link := ArrayGetLink {
  ag_api : loc;
  ag_get : get_env;
  ag_slot : array_get_env;
  ag_fill : fill_env;
  ag_xinc : loc;
  ag_inc : loc
}.

Section Acquire.
  Context {E : Type}
    `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable f : array_get_link.
  Variable fail : buffer_error -> object_heap Id -> E -> object_heap Id -> Prop.
  Variable finalize : Id -> option E -> object_heap Id -> object_heap Id -> Prop.

  Local Notation model := (array_model d fail (released outside finalize)).
  Local Notation slot := (ag_slot f).
  Local Notation fmt := (fill_fmt (ag_fill f)).
  Local Notation runtime := (array_runtime d γ κ ptr outside rest fmt).
  Local Notation receiver := (array_receiver d γ ptr).
  Local Notation auxiliary := (array_auxiliary d).
  Local Notation ticket := (export_ticket γ κ).
  Local Notation locate := (λ _ : unit, array_get_slot d).

  Definition array_get_code : iProp Σ :=
    (⌜ba_empty slot = array_empty d⌝ ∗
     fntbl_entry (ag_api f) (get_body (ag_get f)) ∗
     fntbl_entry (get_type (ag_get f)) BufferCode.impl_Py_TYPE ∗
     fntbl_entry (fn_loc (array_get_slot d)) (array_get_body slot) ∗
     fntbl_entry (ba_start slot) (impl_PyByteArray_AS_STRING (ba_empty slot) (ba_size slot)) ∗
     fntbl_entry (ba_size slot) impl_Py_SIZE ∗
     fntbl_entry (ba_fill slot) (fill_body (ag_fill f)) ∗
     fntbl_entry (fill_retain (ag_fill f)) (impl__Py_XNewRef (ag_xinc f)) ∗
     fntbl_entry (ag_xinc f) (impl_Py_XINCREF (ag_inc f)) ∗
     fntbl_entry (ag_inc f) impl_Py_INCREF)%I.

  Lemma array_get_methods :
    ⊢ get_methods model runtime receiver locate.
  Proof.
    iIntros "!>" (h x w) "Hh Hw".
    iDestruct (known_array with "Hh Hw") as %(-> & Hx & Hlive).
    cbn [array_model get_slot]. rewrite Hx.
    by iApply (array_loan _ _ _ _ _ _ _ _ _ _ false _ Hx Hlive with "Hw Hh").
  Qed.

  Lemma array_get_calls :
    array_get_code -∗ get_calls model runtime receiver ptr id auxiliary ticket locate.
  Proof.
    iIntros "(%Hempty & _ & _ & #Hslot & #Hptr & #Hsize & #Hfill & #Hclone & #Hxinc & #Hinc)
      !>" (k h p v x flags w (_ & Hflags & Hv)) "Hh Hp Hw".
    iDestruct (known_array with "Hh Hw") as %(-> & Hx & Hlive).
    iDestruct "Hh" as "[_ Hh]".
    iAssert (loc_in_bounds p 0) as "#Hbound".
    { iDestruct "Hp" as (bytes _ _) "Hbytes". by iApply heap_mapsto_loc_in_bounds_0. }
    iDestruct (open_array _ _ _ _ _ _ _ _ _ _ Hx Hlive with "Hw") as
      "((%Hn & Htype & Hlen & %q & Hroute) & Hslots & Hclose)".
    iEval (rewrite -Hempty) in "Hroute".
    iPoseProof (wp_Py_SIZE_word _ (ptr x) (array_length d x) with "Hsize") as "#Hread".
    iApply (wp_bytearray_getbuffer _ _ _ _ _ _ _ _ _ _ _ Hv
      with "Hslot Hptr Hread Hbound Hlen Hroute").
    iIntros (len Hlen) "Hlen Hroute". iEval (rewrite Hempty) in "Hroute".
    iPoseProof ("Hclose" with "[Htype Hlen Hroute] Hslots") as "Hw".
    { iFrame "Htype Hlen". iSplit; first done. by iExists q. }
    destruct Hn as [Hnz Hn].
    iPoseProof (wp_valid_fill model runtime (counted_receiver γ ptr) (counted_owned γ ptr)
      id shareable_string (ag_fill f) (ba_fill slot) p (ptr x) (array_address d x) len
      (i2v 0 i32) v (array_length d x) false flags (Some x) w
      Hlen eq_refl Hv Hflags ltac:(by apply andb_false_r)
      with "Hfill [Hclone Hxinc Hinc] [] [Hh] Hp Hw") as "Hcall".
    { iApply (clone_counts with "Hclone Hxinc Hinc"). iApply counted_arguments. }
    { iApply array_format. }
    { by iFrame. }
    iApply wp_fupd. iApply (wp_wand with "Hcall").
    iIntros (r) "(%Hr & [_ Hh] & Hw & Hinit)". destruct Hr as [Hr Hgood].
    iMod (register_array _ _ _ _ _ _ _ _ _ _ _ _ Hx Hlive with "Hinit Hw")
      as (old Hsafe) "[Hcount Hclose]". iModIntro.
    iExists 0%Z. iSplit; first done.
    iExists old. iFrame "Hcount". iSplit; first done. iIntros "Hcount".
    iDestruct ("Hclose" with "Hcount") as "[Hw Hactive]".
    iExists (Returned (Issued p x (byte_buffer (array_address d x) (array_length d x)
      false flags))), w. iFrame "Hw Hactive".
    iSplit; first done. iSplitL "Hh"; first by iFrame.
    iPureIntro. by apply byte_layout.
  Qed.

  Theorem wp_array_acquire :
    array_get_code -∗
    bad_request_spec runtime (fail BadFlags) (get_bad (ag_get f)) (get_filename (ag_get f)) 430 -∗
    acquire_api model runtime receiver ptr id auxiliary ticket (ag_api f).
  Proof.
    iIntros "#Hcode Hbad". iPoseProof "Hcode" as "(_ & #Hapi & #Htype & _)".
    iApply (wp_PyObject_GetBuffer _ _ _ _ _ _ _ locate (ag_get f) with "Hapi").
    iFrame "Htype Hbad". iSplitR.
    { iIntros "!>" (h x w Hnone) "[%Hx _]". cbn [array_model get_slot] in Hnone.
      rewrite Hx in Hnone. discriminate. }
    iSplit; first iApply array_get_methods. by iApply (array_get_calls with "Hcode").
  Qed.

  (* A valid request reaches FillInfo without a diagnostic call. This
     includes writable requests and all combinations of metadata flags. *)
  Theorem wp_array_get_valid h p v x flags w :
    int_value v flags -> bad_flags flags = false ->
    array_get_code -∗ receiver h x -∗ view_space p -∗ runtime w None -∗
    WP get_call (ag_api f) (h,p,v) {{ r, ∃ out,
      ⌜val_to_Z r i32 = Some (encode_result (λ _, 0%Z) (-1) out).1⌝ ∗ receiver h x ∗
      acquisition_post model runtime view_space (view_fields ptr id auxiliary)
        ticket p x flags w out }}.
  Proof.
    iIntros (Hv Hflags) "#Hcode Hh Hp Hw".
    iPoseProof "Hcode" as "(_ & #Hapi & #Htype & _)".
    iDestruct (known_array with "Hh Hw") as %(-> & Hx & Hlive).
    iApply (wp_get_frame (ag_get f) (ag_api f) (ptr x) p v flags _ Hv with "Hapi").
    iIntros (frame Hl) "Hstack".
    iApply (wps_get_flags _ _ _ _ _ _ _ Hl Hv with "Hstack"). iIntros "Hstack".
    rewrite Hflags.
    iPoseProof (array_loan _ _ _ _ _ _ _ _ _ _ false _ Hx Hlive with "Hw Hh") as "Hloan".
    iApply (wps_select_get _ _ _ _ _ _ _ _ _ Hl Hv with "Htype Hstack Hloan").
    iIntros "[Hh Hw]". iPoseProof (array_get_calls with "Hcode") as "#Hcalls".
    have Hslot : get_slot model w x = Some tt by cbn [array_model get_slot]; rewrite Hx.
    by iApply (wp_get_callback model runtime receiver ptr id auxiliary ticket locate
      tt (ptr x) p v x flags w Hslot Hflags Hv with "Hcalls Hh Hp Hw").
  Qed.
End Acquire.
