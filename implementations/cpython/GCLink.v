From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields Thread GCLinks GCInterpreter GCTrackFrame GCAllocCode
  GCAllocRaw GCAllocFrame GCLinkFields GCLinkControls GCScheduling GCLinkFrame.

Local Open Scope string_scope.

Local Tactic Notation "focus_store" ident(id) :=
  lazymatch goal with
  | |- context [lang.Assign _ _ _ _ ?rest] => set id := rest
  end.

Section Link.
  Context `{!refinedcG Σ}.

  (* Link initializes an untracked pair of words and updates the GC
     allocation counter. Inserting into the generation list is a later
     operation, after object initialization. *)
  Theorem wp__PyObject_GC_Link a c e t interp p n threshold enabled (P : iProp Σ) :
    (n + 1)%Z ∈ i32 -> link_entries a c e -∗
    loc_in_bounds interp (ly_size struct__is) -∗
    thread_cell (thread_tls c) t -∗ interpreter_field t interp -∗ prefix_space p -∗
    gc_controls (interpreter_gc interp) n threshold enabled -∗
    scheduler_service e (interpreter_gc interp) t P (check_collection (n + 1) threshold enabled) -∗
    WP call_ptr (link_gc a) p {{ _,
      thread_cell (thread_tls c) t ∗ interpreter_field t interp ∗ gc_fresh p ∗
      gc_controls (interpreter_gc interp) (n + 1) threshold enabled ∗ P }}.
  Proof.
    iIntros (Hinc) "(Hlink & Hthread & Hasgc) #Hbound Htls Hfield (#Hp & Hnext & Hprev)
      (#Hgc & Hcount & Hthreshold & Henabled) Hschedule".
    iPoseProof (gc_thread_get _ _ t with "Hthread") as "#Hget".
    iApply (wp_link_frame with "Hlink"). iIntros (x h b s Hx) "Hx Hh Hb Hs".
    link_jump. focus_store tail. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Hx with "Hx"). iIntros "Hx".
    iPoseProof (wp__Py_AS_GC with "Hasgc Hp") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r ->).
    iApply (wps_store _ _ _ PtrOp with "Hh"); first apply val_of_loc_n_length.
    iIntros (Hh) "Hh". subst tail. focus_store tail.
    iApply (wps_get_thread _ _ _ tt None with "Hget Htls Hb").
    iIntros (Hb) "Hb Htls". subst tail. focus_store tail. wps_bind.
    iPoseProof (read_gc_state _ _ _ Hb with "Hbound") as "#Hstate".
    iApply ("Hstate" with "[$Hb $Hfield]"). iIntros "[Hb Hfield]".
    iApply (wps_store _ _ _ PtrOp with "Hs"); first apply val_of_loc_n_length.
    iIntros (Hs) "Hs". subst tail. focus_store tail.
    iApply (wps_clear_link _ _ NextLink _ _ _ Hh with "Hp Hh [Hnext]"); first by rewrite link_address_next.
    iIntros "Hh Hnext". subst tail. focus_store tail.
    iApply (wps_clear_link _ _ PreviousLink _ _ _ Hh with "Hp Hh Hprev").
    iIntros "Hh Hprev". subst tail. focus_store tail.
    iApply (wps_bump_count _ _ _ _ _ _ Hs Hinc with "Hgc Hs Hcount").
    iIntros "Hs Hcount". subst tail. wps_bind.
    iApply (wp_decision _ _ _ _ _ _ _ _ _ _ Hs Hb
      with "Hs Hb [$Hgc $Hcount $Hthreshold $Henabled] Hschedule").
    iIntros (yes) "Hs Hb Hctrl Hfinish".
    iPoseProof (forget_pointer _ _ Hx with "Hx") as "Hx".
    iPoseProof (forget_pointer _ _ Hh with "Hh") as "Hh".
    iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
    destruct yes.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. link_jump. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hfinish"). iIntros (v) "HP".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. link_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iEval (rewrite /schedule_result) in "Hfinish". by iFrame.
  Qed.

  Corollary wp_link_quiet a c e t interp p n threshold enabled :
    (n + 1)%Z ∈ i32 -> ((n + 1 ≤ threshold)%Z ∨ enabled = 0 ∨ threshold = 0) ->
    link_entries a c e -∗ loc_in_bounds interp (ly_size struct__is) -∗
    thread_cell (thread_tls c) t -∗ interpreter_field t interp -∗ prefix_space p -∗
    gc_controls (interpreter_gc interp) n threshold enabled -∗
    WP call_ptr (link_gc a) p {{ _,
      thread_cell (thread_tls c) t ∗ interpreter_field t interp ∗ gc_fresh p ∗
      gc_controls (interpreter_gc interp) (n + 1) threshold enabled }}.
  Proof.
    iIntros (Hinc Hquiet) "Hlink Hbound Htls Hfield Hprefix Hctrl".
    iPoseProof (wp__PyObject_GC_Link _ _ _ _ _ _ _ _ _ True%I Hinc with
      "Hlink Hbound Htls Hfield Hprefix Hctrl []") as "Hcall".
    { have Hskip : check_collection (n + 1) threshold enabled = false.
      { apply not_true_is_false. rewrite /check_collection !andb_true_iff !bool_decide_eq_true. lia. }
      by rewrite Hskip. }
    iApply (wp_wand with "Hcall"). iIntros (v) "(Htls & Hfield & Hfresh & Hctrl & _)". by iFrame.
  Qed.
End Link.
