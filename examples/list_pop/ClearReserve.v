From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Exception.
From SnakeEyes.CAPI Require Import Unary Reference Exception.
From SnakeEyes.CPython Require Import SizeDispatch Immortal Increment CountWord Decrement Release
  ReleaseCode ExceptionCode Thread Raised Clear GCTrackFrame NoMemoryGuard MemoryErrorCode
  ReserveFields ReserveCells ReserveState ReservePop ReservePool ReserveHeap.

Local Open Scope Z_scope.

Section Clear.
  Context `{!refinedcG Σ}.
  Variable o : oom_env.
  Variable g : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation reserve := (reserve_heap o g d t interp cls mt).
  Local Notation owner := (error_owner d interp cls).
  Local Notation fallback := (last_resort interp).

  (* Reporting only increments the low count. Clearing the active
     error also needs the high word for the full-width decrement. *)
  Definition clear_heap pool err : iProp Σ :=
    (reserve pool err ∗ upper_half fallback)%I.

  Definition ready_to_recycle p : iProp Σ :=
    (object_type p cls ∗ loc_in_bounds p (ly_size MemoryErrorCode.struct_baseexception) ∗
      pointer_word (exception_dict p) NULL_loc ∗
      pointer_word (exception_args p) (empty_tuple (reserve_runtime d)) ∗
      full_count p 0 1)%I.

  (* Recycling a mortal instance is the remaining deallocator
     obligation. It may update the free list and GC generation. It
     receives the instance only after the zero count has been stored. *)
  Definition recycle_service dealloc : iProp Σ :=
    (□ ∀ p pool err, ready_to_recycle p -∗ reserve pool err -∗
      WP call_ptr dealloc p {{ _, ∃ fresh, reserve fresh err }})%I.

  Definition pool_release (_ : loc) (_ : option loc) (_ _ : reserve_world) := True.

  Lemma release_memory_error dealloc :
    recycle_service dealloc -∗ release_counts clear_heap owner pool_release dealloc.
  Proof.
    iIntros "#Hrecycle !>" (p e pool err _) "[%He [Htype Hactive]] [Hpool Hupper]".
    subst e. iDestruct "Hactive" as "[[%Hp Hlow]|(Hb & Hd & Ha & Hlow & Hhigh)]".
    - subst p. iDestruct (join_count with "Hlow Hupper") as (q _) "[Hfull Hsplit]".
      iExists (max_int u32), q. iFrame "Hfull". iSplit; first done.
      rewrite /release_next. iIntros "Hfull".
      iDestruct ("Hsplit" $! (max_int u32) with "[] [] Hfull") as "[_ Hupper]"; first done.
      { done. }
      iModIntro. iExists pool. by iFrame.
    - iDestruct (join_count with "Hlow Hhigh") as (q Hq) "[Hfull _]".
      destruct Hq as [Hbad | ->]; first done.
      iExists 1, 1%Qp. iFrame "Hfull". iSplit; first done.
      rewrite /release_next. iIntros "Hzero".
      iPoseProof ("Hrecycle" $! p pool err with "[$Htype $Hb $Hd $Ha $Hzero] Hpool") as "H".
      iApply (wp_wand with "H"). iIntros (_) "H". iDestruct "H" as (fresh) "Hpool".
      iExists fresh. by iFrame.
  Qed.

  Lemma clear_access : ⊢ pending_access clear_heap owner t.
  Proof.
    iIntros "!>" (pool old) "[Hw Hupper]".
    iDestruct (reserve_pending o g d t interp cls mt with "Hw") as "[$ Hclose]".
    iIntros (fresh) "Hpending". iFrame "Hupper". by iApply "Hclose".
  Qed.

  Lemma clear_tls : ⊢ thread_access clear_heap (thread_tls g) t.
  Proof.
    iIntros "!>" (pool err) "[Hw Hupper]".
    iDestruct (reserve_tls with "Hw") as "[$ Hclose]".
    iIntros "Htls". iFrame "Hupper". by iApply "Hclose".
  Qed.

  Definition reserve_clear_entries api : iProp Σ :=
    (∃ env helper restore dealloc check,
      fntbl_entry api (ExceptionCode.impl_PyErr_Clear helper (get_thread g)) ∗
      fntbl_entry (get_thread g) (ExceptionCode.impl__PyThreadState_GET (thread_tls g)) ∗
      fntbl_entry helper (ExceptionCode.impl__PyErr_Clear restore) ∗
      fntbl_entry restore (restore_body env) ∗
      fntbl_entry (restore_set env) (ExceptionCode.impl__PyErr_SetRaisedException
        (restore_xdecref env)) ∗
      fntbl_entry (restore_xdecref env) (ReleaseCode.impl_Py_XDECREF (restore_decref env)) ∗
      fntbl_entry (restore_decref env) (ReleaseCode.impl_Py_DECREF dealloc check) ∗
      fntbl_entry check ReleaseCode.impl_snakeeyes_immortal_bit ∗
      recycle_service dealloc)%I.

  (* CPython clears the pending field before the possible deallocator
     call. The replacement can be read back through the same thread. *)
  Theorem wp_reserve_clear api :
    reserve_clear_entries api -∗
    clear_spec clear_heap (λ p, pool_release p None) api.
  Proof.
    iDestruct 1 as (env helper restore dealloc check)
      "(Hapi & Hget & Hclear & Hrestore & Hset & Hxdec & Hdec & Hbit & Hrecycle)".
    iPoseProof (wp__PyThreadState_GET clear_heap _ _ t with "Hget []") as "Hthread";
      first iApply clear_tls.
    iPoseProof (release_memory_error with "Hrecycle") as "Hrelease".
    iPoseProof (wp_Py_XDECREF with "Hxdec Hdec Hbit Hrelease") as "Hdecrement".
    iPoseProof (wp__PyErr_SetRaisedException clear_heap owner
      (λ err p, pool_release p err) _ _ t with "Hset [] Hdecrement") as "Hreplace";
      first iApply clear_access.
    iPoseProof (wp__PyErr_Clear with "Hclear Hrestore Hreplace") as "Hreset".
    by iApply (wp_PyErr_Clear with "Hapi Hthread Hreset").
  Qed.
End Clear.
