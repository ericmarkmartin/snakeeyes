From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCode ReleaseCounts
  BufferCode BufferStorage BufferRelease ByteArrayViewCode ByteArrayExports
  ByteArrayHeap ByteArrayRuntime ByteArrayRegister.

Local Open Scope string_scope.

Section Release.
  Context {E : Type}
    `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable fmt : loc.
  Variable fail : buffer_error -> object_heap Id -> E -> object_heap Id -> Prop.
  Variable finalize : Id -> option E -> object_heap Id -> object_heap Id -> Prop.

  Local Notation model := (array_model d fail (released outside finalize)).
  Local Notation runtime := (array_runtime d γ κ ptr outside rest fmt).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation auxiliary := (array_auxiliary d).
  Local Notation ticket := (export_ticket γ κ).
  Local Notation locate := (λ _ : unit, array_drop_slot d).

  Lemma array_release_methods :
    ⊢ release_methods model runtime ptr id auxiliary ticket locate.
  Proof.
    iIntros "!>" (p i w err) "Hactive Hw".
    iDestruct (known_array_owner with "Hactive Hw") as %(Hx & Hlive & _).
    cbn [array_model release_slot]. rewrite Hx.
    by iApply (array_loan _ _ _ _ _ _ _ _ _ _ true _ Hx Hlive with "Hw Hactive").
  Qed.

  Lemma array_release_calls :
    fntbl_entry (fn_loc (array_drop_slot d)) impl_bytearray_releasebuffer -∗
    release_calls model runtime owned ptr id auxiliary ticket locate.
  Proof.
    iIntros "#Hslot !>" (p i k w err Hslot) "Hactive Hw".
    iApply wp_fupd. iMod (retire_array with "Hactive Hw") as (n Hn) "[Hcount Hclose]".
    iPoseProof (wp_bytearray_releasebuffer _ _ p _ Hn with "Hslot Hcount") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (r) "Hcount". iModIntro. iExists w. iSplit; first done.
    by iApply "Hclose".
  Qed.

  (* The descriptor is cleared before the owner's release. If the last
     mortal reference is lost the deallocator gets the updated table
     and the decremented export count, including on an error path. *)
  Theorem wp_array_release api dec ty check dealloc :
    fntbl_entry api (impl_PyBuffer_Release dec ty) -∗
    fntbl_entry ty BufferCode.impl_Py_TYPE -∗
    fntbl_entry (fn_loc (array_drop_slot d)) impl_bytearray_releasebuffer -∗
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside (array_store d κ ptr rest fmt) finalize dealloc -∗
    release_api model runtime ptr id auxiliary ticket api.
  Proof.
    iIntros "Hapi Htype Hslot Hdec Hcheck Hlast".
    iApply (wp_PyBuffer_Release _ _ owned _ _ _ _ locate with "Hapi").
    iFrame "Htype". iSplit; first iApply array_release_methods.
    iSplitR.
    { iIntros "!>" (p i w err Hnone [Hx _]). cbn [array_model release_slot] in Hnone.
      rewrite Hx in Hnone. discriminate. }
    iSplitL "Hslot"; first by iApply (array_release_calls with "Hslot").
    iApply (drop_owner_counts with "Hdec Hcheck").
    by iApply (counted_release with "Hlast").
  Qed.
End Release.
