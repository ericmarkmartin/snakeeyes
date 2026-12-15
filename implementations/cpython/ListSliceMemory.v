From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result SequenceStorage Slices.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference Slices Status Memory.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListCounts ListRows ListRuntime ListSetRelease ListDeleteCounts
  NoMemoryCode NoMemoryGuard NoMemoryApi GCTrackFrame ReserveState ReserveHeap
  MemoryTable MemoryFrame MemoryApi MemoryGC MemMoveModel MemCopyModel
  ListSliceCode ListResizeFrame ListSliceFrame ListSliceDispatch ListSliceExit
  ListServices ListClearFrame ListSliceService ListSliceApi.

Local Open Scope Z_scope.

Section Install.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable o : oom_env.
  Variable g : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation reserve := (reserve_heap o g d t interp cls mt).
  Variable effects : sequence_effects Id loc.
  Variable model : slice_model (sequence_world Id) Id loc.

  (* The shrink and clear paths use a single installed Mem-domain
     allocator. All error and memory wrappers are the extracted bodies.
     The configured allocator callbacks remain separate obligations. *)
  Definition deletion_program env r e c api : iProp Σ :=
    (slice_dispatch e api ∗ fntbl_entry (sl_locked e) (slice_locked e) ∗
     fntbl_entry (sl_size e) impl_Py_SIZE ∗ fntbl_entry (sl_memmove e) memmove_body ∗
     fntbl_entry (sl_memcpy e) memcpy_body ∗ resize_entries env r ∗
     clear_entries c (sl_clear e) ∗
     list_release_entries token γ η ptr outside resident reserve effects (sl_xdecref e) ∗
     ∃ helper xdec dec inc init N tbl,
       fntbl_entry (resize_error r) (impl_PyErr_NoMemory helper (get_thread g)) ∗
       reporter o helper xdec dec ∗ reserve_code o g d inc init ∗
       fntbl_entry (resize_realloc r) (memory_body (reserve_runtime d) MemDomain ReallocOp) ∗
       fntbl_entry (cl_mem_free c) (memory_body (reserve_runtime d) MemDomain FreeOp) ∗
       fixed_allocator N (reserve_runtime d) MemDomain tbl ∗
       realloc_callback (aligned_ticket token) MemDomain tbl ∗
       free_callback (aligned_ticket token) MemDomain tbl)%I.

  Lemma install_deletion env r e c api :
    (∀ x w pool, Runtime.Slices.resize_error model x w (selected_error interp pool) w) ->
    deletion_program env r e c api -∗
    list_delete_entries token γ η ptr outside resident reserve effects model env r e c api.
  Proof.
    iIntros (Hresize)
      "(Hdispatch & Hlocked & Hsize & Hmove & Hcopy & Hresize & Hclear & #Hrelease & Hmemory)".
    iDestruct "Hmemory" as (helper xdec dec inc init N tbl)
      "(Hapi & Hreport & Hcode & Hrealloc & Hfree & #Htable & Hresize_cb & Hfree_cb)".
    iAssert (slice_null_drop e) as "#Hnull".
    { iDestruct "Hrelease" as (drop dealloc check) "(Hxdec & _)".
      by iApply (wp_slice_null_drop with "Hxdec"). }
    iAssert (list_services token o g d r)
      with "[Hapi Hreport Hcode Hrealloc Hresize_cb]" as "Hservices".
    { iExists helper, xdec, dec, inc, init, N, tbl. by iFrame. }
    iPoseProof (reserve_shrink_ready token o g d t interp cls mt model r Hresize
      with "Hservices") as "Hready".
    iPoseProof (wp_free_api with "Hfree Htable Hfree_cb") as "Hfree".
    by iFrame "Hdispatch Hlocked Hsize Hmove Hcopy Hnull Hresize Hready Hclear Hfree Hrelease".
  Qed.
End Install.
