From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen GCHeader
  GCReference ReferenceTrace ReferenceTrack ObjectDropCode ObjectDropType
  ObjectDropFrame ObjectFreeSlot.

Local Open Scope string_scope.

Section Drop.
  Context `{!refinedcG Σ}.
  Implicit Types (P Q : iProp Σ).

  (* The destructor is loaded before notifying the tracer. After
     reentry, _Py_Dealloc invokes the saved pointer without reading
     the object or its type again. *)
  Theorem wp__Py_Dealloc_from api rt get p t target hook P Q :
    fntbl_entry api (impl__Py_Dealloc rt get) -∗
    reads_ptr P (call_ptr get p) t -∗ P -∗ destructor_slot t target -∗ tracer_state rt hook -∗
    (P -∗ destructor_slot t target -∗ tracer_state rt hook -∗
      tracer_visit hook p true (WP call_ptr target p {{ _, Q }})) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hfn #Hget HP Hslot Htracer Hvisit".
    iApply (wp_dealloc_frame with "Hfn"). iIntros (a fn tr ty d) "Ha Hfn Htr Hty Hd".
    iApply wps_goto; [reflexivity|iNext]. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iPoseProof (read_drop_type _ a with "Hget") as "#Htype".
    iApply ("Htype" with "[$Ha $HP]"). iIntros "[Ha HP]".
    iApply (wps_store _ _ _ PtrOp with "Hty"); first apply val_of_loc_n_length.
    iIntros (Hty) "Hty". wps_bind. iPoseProof (read_cursor ty t) as "#Hlocal".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_dealloc" target
      ltac:(by eexists) with "Hlocal") as "#Hread".
    iApply ("Hread" with "[$Hty $Hslot]"); first done. iIntros "[Hty Hslot]".
    iApply (wps_store _ _ _ PtrOp with "Hfn"); first apply val_of_loc_n_length.
    iIntros (Hfn) "Hfn". iPoseProof (forget_word with "Hty") as "Hty".
    iApply (wps_reftracer_track _ _ _ _ _ _ _ _ _ _ (destroy_trace_site rt get a fn tr ty d)
      with "Ha Htr Hd Htracer (Hvisit HP Hslot)").
    iIntros "Ha Htr Hd Hcall".
    by iApply (wps_dealloc_invoke with "Ha [$Hfn] Htr Hty Hd Hcall").
  Qed.

  Theorem wp__Py_Dealloc api rt get p t target hook Q :
    fntbl_entry api (impl__Py_Dealloc rt get) -∗ fntbl_entry get impl_Py_TYPE -∗
    type_word p t -∗ destructor_slot t target -∗ tracer_state rt hook -∗
    (type_word p t -∗ destructor_slot t target -∗ tracer_state rt hook -∗
      tracer_visit hook p true (WP call_ptr target p {{ _, Q }})) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hfn Hget Htype Hslot Htracer Hvisit".
    iApply (wp__Py_Dealloc_from with "Hfn [Hget] Htype Hslot Htracer Hvisit").
    by iApply wp_Py_TYPE_word.
  Qed.

  Definition object_drop_entries api rt get slot :=
    (fntbl_entry api (impl__Py_Dealloc rt get) ∗ fntbl_entry get impl_Py_TYPE ∗
      fntbl_entry slot (impl_object_dealloc get))%I.

  Definition object_slots t slot free :=
    (destructor_slot t slot ∗ free_slot t free)%I.

  Corollary wp_drop_object api rt get slot free p t Q :
    object_drop_entries api rt get slot -∗ tracer_disabled rt -∗
    type_word p t -∗ object_slots t slot free -∗
    (type_word p t -∗ object_slots t slot free -∗ tracer_disabled rt -∗
      WP call_ptr free p {{ _, Q }}) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "(Hfn & #Hget & Hslot) Htracer Hword [Hdealloc Hfree] Hcb".
    iApply (wp__Py_Dealloc _ _ _ _ _ _ None with "Hfn Hget Hword Hdealloc Htracer").
    iIntros "Hword Hdealloc Htracer".
    iApply (wp_object_dealloc with "Hslot Hget Hword Hfree").
    iIntros "Hword Hfree". by iApply ("Hcb" with "Hword [$Hfree $Hdealloc] Htracer").
  Qed.
End Drop.
