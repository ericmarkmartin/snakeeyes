From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields GCTrackCode GCLinks GCSetLinks GCInterpreter GCTrackFrame.

Local Open Scope string_scope.

Local Tactic Notation "focus_store" ident(id) :=
  lazymatch goal with
  | |- context [lang.Assign _ _ _ _ ?rest] => set id := rest
  end.

Section Track.
  Context `{!refinedcG Σ}.

  (* A back-link can be represented by its numeric address, or by
     the direct pointer cast on a path with both flag bits clear. *)
  Definition track_services e api (record : loc -> link) : iProp Σ :=
    (fntbl_entry api (track_body e) ∗
     fntbl_entry (set_next e) impl__PyGCHead_SET_NEXT ∗
     (∀ h dest, link_cell h PreviousLink (Numeric 0) -∗
        link_cell dest NextLink (Pointer h) -∗
        WP call_pair (set_prev e) h dest {{ _,
          link_cell h PreviousLink (record dest) ∗ link_cell dest NextLink (Pointer h) }}) ∗
     fntbl_entry (get_interpreter e) (impl__PyInterpreterState_GET (get_thread e)) ∗
     fntbl_entry (get_thread e) (impl__PyThreadState_GET (thread_tls e)) ∗
     fntbl_entry (as_gc e) impl__Py_AS_GC)%I.

  Definition insertion (record : loc -> link) head tail p : iProp Σ :=
    (gc_tail head (gc_head p) ∗ link_cell tail NextLink (Pointer (gc_head p)) ∗
     link_cell (gc_head p) PreviousLink (record tail))%I.

  (* The three helper calls and the final direct write only need the
     two cells that close the old cycle plus the fresh blank preheader. *)
  Lemma wp_track_services record e api t interp head tail p :
    track_services e api record -∗ track_context e t interp head -∗ gc_tail head tail -∗ gc_fresh p -∗
    WP call_ptr api p {{ _, track_context e t interp head ∗ insertion record head tail p }}.
  Proof.
    iIntros "(Hapi & #Hnext & Hprev & Hinterp & Hthread & Hasgc)
      (Htls & Hfield & Hgen) Hend [Hg_next Hg_prev]".
    iApply (wp_track_frame with "Hapi"). iIntros (f Ha) "Ha Hg Hl Hh Hi".
    iApply wps_goto; first by rewrite /track_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=. focus_store s. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iAssert (loc_in_bounds (gc_head p) 16) as "#Hbound".
    { by iDestruct "Hg_next" as "[$ _]". }
    iPoseProof (wp__Py_AS_GC with "Hasgc Hbound") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r ->).
    iApply (wps_store _ _ _ PtrOp with "Hg"); first apply val_of_loc_n_length.
    iIntros (Hg) "Hg". subst s. focus_store s. wps_bind.
    iPoseProof (wp__PyInterpreterState_GET with "Hinterp Hthread Htls Hfield") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(-> & Htls & Hfield)".
    iApply (wps_store _ _ _ PtrOp with "Hi"); first apply val_of_loc_n_length.
    iIntros (Hi) "Hi". subst s. focus_store s. wps_bind.
    iPoseProof (read_generation _ interp head Hi) as "#Hread".
    iApply ("Hread" with "[$Hi $Hgen]"). iIntros "[Hi Hgen]".
    iApply (wps_store _ _ _ PtrOp with "Hh"); first apply val_of_loc_n_length.
    iIntros (Hh) "Hh". subst s. focus_store s. wps_bind.
    iApply (wp_read_tail _ _ _ _ Hh with "Hh Hend"). iIntros "Hh [Hhead Htail]".
    iApply (wps_store _ _ _ PtrOp with "Hl"); first apply val_of_loc_n_length.
    iIntros (Hl) "Hl". subst s.
    iPoseProof (wp__PyGCHead_SET_NEXT with "Hnext [] Htail Hg_next") as "Hcall";
      first iApply valid_link.
    iApply (wps_call_link _ _ _ _ _ _ _ _ _ Hl Hg with "Hl Hg Hcall").
    iIntros "Hl Hg [Htail Hg_next]".
    iPoseProof ("Hprev" with "Hg_prev Htail") as "Hcall".
    iApply (wps_call_link _ _ _ _ _ _ _ _ _ Hg Hl with "Hg Hl Hcall").
    iIntros "Hg Hl [Hg_prev Htail]".
    iPoseProof (wp__PyGCHead_SET_NEXT with "Hnext [] Hg_next Hhead") as "Hcall";
      first iApply valid_link.
    iApply (wps_call_link _ _ _ _ _ _ _ _ _ Hg Hh with "Hg Hh Hcall").
    iIntros "Hg Hh [Hg_next Hhead]". wps_bind. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Hg with "Hg"). iIntros "Hg".
    iApply (wp_link_value _ (gc_head p) with "[] Hg_next"); first iApply valid_link.
    iIntros (v Hv) "Hg_next".
    iApply (wps_write_link _ _ _ _ PreviousLink _ _ _ _ Hh Hv with "Hh Hhead").
    iIntros "Hh Hhead". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hg with "Hg") as "Hg".
    iPoseProof (forget_pointer _ _ Hl with "Hl") as "Hl".
    iPoseProof (forget_pointer _ _ Hh with "Hh") as "Hh".
    iPoseProof (forget_pointer _ _ Hi with "Hi") as "Hi".
    iFrame "Ha Hg Hl Hh Hi". iSplitL "Htls Hfield Hgen"; first by iFrame.
    by iFrame.
  Qed.

  Theorem wp__PyObject_GC_TRACK e api t interp head tail p :
    track_entries e api -∗ track_context e t interp head -∗ gc_tail head tail -∗ gc_fresh p -∗
    WP call_ptr api p {{ _, track_context e t interp head ∗ gc_inserted head tail p }}.
  Proof.
    iIntros "(Hapi & Hnext & Hprev & Hinterp & Hthread & Hasgc) Hctx Htail Hfresh".
    iApply (wp_track_services (λ l, Numeric l.2) e with "[Hapi Hnext Hprev Hinterp Hthread Hasgc] Hctx Htail Hfresh").
    iFrame. iIntros (h dest) "Hcell Hlink".
    iApply (wp_gc_set_prev with "Hprev [] Hcell Hlink"). iApply valid_link.
  Qed.
End Track.

Section List.
  Local Open Scope list_scope.
  Local Open Scope Z_scope.
  Context `{!refinedcG Σ}.

  (* Forward links and the sentinel's back-link retain provenance.
     Other back-links can carry GC flags in their two low bits. *)
  Definition back_link node pred : iProp Σ :=
    (∃ flags, ⌜0 ≤ flags ≤ 3⌝ ∗
       link_cell node PreviousLink (Numeric (Z.lor flags (pred : loc).2)))%I.

  Fixpoint gc_chain (head pred : loc) (objects : list loc) : iProp Σ :=
    match objects with
    | [] => gc_tail head pred
    | x :: xs =>
        (link_cell pred NextLink (Pointer (gc_head x)) ∗ back_link (gc_head x) pred ∗
         gc_chain head (gc_head x) xs)%I
    end.

  Definition gc_generation head objects := gc_chain head head objects.

  Lemma gc_chain_tail head pred objects p :
    gc_chain head pred objects -∗
    ∃ tail, gc_tail head tail ∗
      (gc_inserted head tail p -∗ gc_chain head pred (objects ++ [p])).
  Proof.
    iInduction objects as [|x xs] "IH" forall (pred).
    - iIntros "Htail". iExists pred. iFrame "Htail".
      iIntros "(Htail & Hnext & Hprev)". simpl. iFrame "Htail Hnext".
      iExists 0. by iFrame.
    - iIntros "(Hnext & Hback & Hchain)".
      iDestruct ("IH" with "Hchain") as (tail) "[Htail Hclose]".
      iExists tail. iFrame "Htail". iIntros "Hinserted". simpl.
      iFrame "Hnext Hback". by iApply "Hclose".
  Qed.

  Theorem wp_track_append e api t interp head objects p :
    track_entries e api -∗ track_context e t interp head -∗
    gc_generation head objects -∗ gc_fresh p -∗
    WP call_ptr api p {{ _,
      track_context e t interp head ∗ gc_generation head (objects ++ [p]) }}.
  Proof.
    iIntros "Hentries Hctx Hlist Hfresh".
    iDestruct (gc_chain_tail _ _ _ p with "Hlist") as (tail) "[Htail Hclose]".
    iPoseProof (wp__PyObject_GC_TRACK with "Hentries Hctx Htail Hfresh") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hctx Hinserted]".
    iFrame "Hctx". by iApply "Hclose".
  Qed.
End List.
