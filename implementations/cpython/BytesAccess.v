From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCode ReleaseCounts
  BufferCode BufferRequest BufferGetFrame BufferGet BufferStorage BufferRelease
  BufferRegistration BufferFillOwner BufferInstall BufferFillExport
  BytesBufferCode BytesBuffer BytesHeap.

Section Bytes.
  Context {E : Type}
    `{Countable Id, Countable T, !Infinite T, !objectsG Σ Id, !refinedcG Σ,
      !ghost_mapG Σ T (export_view Id Id)}.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable fmt : loc.
  Variable fail : buffer_error -> object_heap Id -> E -> object_heap Id -> Prop.
  Variable finalize : Id -> option E -> object_heap Id -> object_heap Id -> Prop.

  Local Notation model := (bytes_model (T:=T) d fail (released outside finalize)).
  Local Notation payload := (format_runtime (bytes_state d ptr rest) fmt).
  Local Notation runtime := (bytes_runtime (T:=T) d γ κ ptr outside rest fmt).
  Local Notation receiver := (bytes_receiver d γ ptr).
  Local Notation auxiliary := (bytes_auxiliary (T:=T) d).
  Local Notation start := (bytes_start ptr).
  Local Notation ticket := (export_ticket γ κ).
  Local Notation locate := (λ _ : unit, bytes_slot d).

  Lemma bytes_methods :
    ⊢ get_methods model runtime receiver locate.
  Proof.
    iIntros "!>" (h x w) "Hh Hw".
    iDestruct (known_bytes with "Hh Hw") as %(-> & Hx & Hlive).
    rewrite /bytes_model /= Hx.
    by iApply (bytes_loan _ _ _ _ _ _ _ _ _ _ false _ Hx Hlive with "Hw Hh").
  Qed.

  Lemma bytes_calls fill size :
    fntbl_entry (fn_loc (bytes_slot d)) (impl_bytes_buffer_getbuffer fill size) -∗
    fntbl_entry size impl_Py_SIZE -∗
    fill_info_api model runtime (counted_receiver γ ptr) (counted_owned γ ptr)
      start shareable_string fill -∗
    get_calls model runtime receiver ptr start auxiliary ticket locate.
  Proof.
    iIntros "#Hslot #Hsize #Hfill !>" (k h p v x flags w (_ & _ & Hv)) "Hh Hp Hw".
    iDestruct (known_bytes with "Hh Hw") as %(-> & Hx & Hlive).
    iDestruct "Hh" as "[_ Hh]".
    iDestruct (open_bytes _ _ _ _ _ _ _ _ _ _ Hx Hlive with "Hw") as
      "((%Hn & #Hbounds & Htype & Hlen) & Hslots & Hclose)".
    iApply (wp_bytes_buffer_getbuffer _ _ _ _ _ _ _ _ _ Hv with "Hslot Hsize Hbounds Hlen").
    iIntros (len Hlen) "Hlen".
    iPoseProof ("Hclose" with "[$Hbounds $Htype $Hlen] Hslots") as "Hw"; first done.
    destruct Hn as [Hnz Hn].
    iPoseProof (wp_fill_and_register γ κ ptr outside payload model start shareable_string
      fill p (ptr x) len (i2v 1 i32) v x x (bytes_count d x) true flags w
      Hnz Hlen Hn eq_refl Hv with "Hfill Hh Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hresult".
    iDestruct "Hresult" as (out after [Hout Hr]) "(Hh & Hw & Hview)".
    iExists out, after. iFrame "Hw". iSplit; first done.
    iSplitL "Hh"; first by iFrame.
    destruct out as [i|e]; last done.
    iDestruct "Hview" as "[%Hok [Hfields Hticket]]".
    iDestruct "Hfields" as "(#Hp & Hn & %Howner & Ho & Hb & Hi & Hro & Hd & Haux)".
    have Hprovider : provider i = x by destruct Hout as [_ Hi]; rewrite Hi.
    iFrame "Hticket Hp Hn Ho Hb Hi Hro Hd Haux". by rewrite Hprovider.
  Qed.

  Theorem wp_bytes_acquire api env fill size :
    fntbl_entry api (get_body env) -∗ fntbl_entry (get_type env) BufferCode.impl_Py_TYPE -∗
    bad_request_spec runtime (fail BadFlags) (get_bad env) (get_filename env) 430 -∗
    fntbl_entry (fn_loc (bytes_slot d)) (impl_bytes_buffer_getbuffer fill size) -∗
    fntbl_entry size impl_Py_SIZE -∗
    fill_info_api model runtime (counted_receiver γ ptr) (counted_owned γ ptr)
      start shareable_string fill -∗
    acquire_api model runtime receiver ptr start auxiliary ticket api.
  Proof.
    iIntros "Hapi Htype Hbad Hslot Hsize Hfill".
    iApply (wp_PyObject_GetBuffer _ _ _ _ _ _ _ locate with "Hapi").
    iFrame "Htype Hbad". iSplitR.
    - iIntros "!>" (h x w Hmissing) "[%Hx _] _".
      rewrite /bytes_model /= Hx in Hmissing. discriminate.
    - iSplitR; first iApply bytes_methods.
      by iApply (bytes_calls with "Hslot Hsize Hfill").
  Qed.

  Lemma bytes_release_methods :
    ⊢ release_methods model runtime ptr start auxiliary ticket locate.
  Proof.
    iIntros "!>" (p i w err) "Hactive Hw".
    iDestruct (known_owner with "Hactive Hw") as %[Hx Hlive].
    by iApply (bytes_loan _ _ _ _ _ _ _ _ _ _ true _ Hx Hlive with "Hw Hactive").
  Qed.

  Theorem wp_bytes_release api dec ty check dealloc :
    fntbl_entry api (impl_PyBuffer_Release dec ty) -∗
    fntbl_entry ty BufferCode.impl_Py_TYPE -∗
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside (registered_state (T:=T) (B:=Id) κ payload)
      finalize dealloc -∗
    release_api model runtime ptr start auxiliary ticket api.
  Proof.
    iIntros "Hapi Htype Hdec Hcheck Hlast".
    iApply (wp_registered_release γ κ ptr outside payload model auxiliary finalize start
      locate api dec ty check dealloc eq_refl with "Hapi Htype Hdec Hcheck Hlast").
    - iIntros "!>" (p i) "[_ Haux]". by iApply (installed_suffix with "Haux").
    - iApply bytes_release_methods.
    - iIntros "!>" (p i k w err Hrelease). discriminate.
  Qed.
End Bytes.
