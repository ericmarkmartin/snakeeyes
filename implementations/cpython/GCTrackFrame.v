From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields Thread GCTrackCode GCLinks GCSetLinks GCInterpreter.

Local Open Scope string_scope.

Record track_env := TrackEnv {
  set_next : loc;
  set_prev : loc;
  get_interpreter : loc;
  get_thread : loc;
  thread_tls : loc;
  as_gc : loc;
}.

Definition track_body e :=
  impl__PyObject_GC_TRACK (set_next e) (set_prev e) (get_interpreter e) (as_gc e).

Record track_frame := TrackFrame {
  original_slot : loc;
  gc_slot : loc;
  last_slot : loc;
  generation_slot : loc;
  interpreter_slot : loc;
}.

Definition track_blocks e f :=
  subst_stmt [("op", val_of_loc (original_slot f)); ("gc", val_of_loc (gc_slot f));
    ("last", val_of_loc (last_slot f)); ("generation0", val_of_loc (generation_slot f));
    ("interp", val_of_loc (interpreter_slot f))] <$> f_code (track_body e).

Section Track.
  Context `{!refinedcG Σ}.

  Definition track_entries e api : iProp Σ :=
    (fntbl_entry api (track_body e) ∗
     fntbl_entry (set_next e) impl__PyGCHead_SET_NEXT ∗
     fntbl_entry (set_prev e) impl_snakeeyes_gc_set_prev ∗
     fntbl_entry (get_interpreter e) (impl__PyInterpreterState_GET (get_thread e)) ∗
     fntbl_entry (get_thread e) (impl__PyThreadState_GET (thread_tls e)) ∗
     fntbl_entry (as_gc e) impl__Py_AS_GC)%I.

  Definition track_context e t interp head : iProp Σ :=
    (thread_cell (thread_tls e) t ∗ interpreter_field t interp ∗ generation_field interp head)%I.

  Definition track_post f (Φ : val -> iProp Σ) v : iProp Σ :=
    (original_slot f ↦|void*| ∗ gc_slot f ↦|void*| ∗ last_slot f ↦|void*| ∗ generation_slot f ↦|void*| ∗
     interpreter_slot f ↦|void*| ∗ Φ v)%I.

  Lemma wp_track_frame e api p (Φ : val -> iProp Σ) :
    fntbl_entry api (track_body e) -∗
    (∀ f, ⌜has_layout_loc (original_slot f) void*⌝ -∗ original_slot f ↦ val_of_loc p -∗
       gc_slot f ↦|void*| -∗ last_slot f ↦|void*| -∗ generation_slot f ↦|void*| -∗ interpreter_slot f ↦|void*| -∗
       WPs Goto "#0" {{ track_blocks e f, track_post f Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hapi Hnext".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|g [|l [|h [|i [|? ?]]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hg & Hl & Hh & Hi & _)".
      set f := TrackFrame a g l h i. iExists (track_post f Φ). iSplitL.
      + by iApply ("Hnext" $! f with "[] Ha Hg Hl Hh Hi").
      + iIntros (v) "(Ha & Hg & Hl & Hh & Hi & Hpost)". by iFrame.
  Qed.

  Lemma wps_call_link api a b x y (Q : iProp Σ) s blocks Φ :
    has_layout_loc a void* -> has_layout_loc b void* ->
    a ↦ val_of_loc x -∗ b ↦ val_of_loc y -∗
    WP call_pair api x y {{ _, Q }} -∗
    (a ↦ val_of_loc x -∗ b ↦ val_of_loc y -∗ Q -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (expr: (Call (Val api) [@{expr} use{PtrOp} (Val a); use{PtrOp} (Val b)]); s)
      {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb Hcall Hnext". wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "Hcall"). iIntros (v) "HQ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply ("Hnext" with "Ha Hb HQ").
  Qed.

  (* The two endpoint cells are disjoint even for the empty list,
     when head = tail. Only the new tail's masked link is numeric. *)
  Definition gc_fresh p : iProp Σ :=
    (link_cell (gc_head p) NextLink (Numeric 0) ∗
     link_cell (gc_head p) PreviousLink (Numeric 0))%I.

  Definition gc_tail head tail : iProp Σ :=
    (link_cell head PreviousLink (Pointer tail) ∗ link_cell tail NextLink (Pointer head))%I.

  Definition gc_inserted head tail p : iProp Σ :=
    (gc_tail head (gc_head p) ∗ link_cell tail NextLink (Pointer (gc_head p)) ∗
     link_cell (gc_head p) PreviousLink (Numeric tail.2))%I.

  Lemma wp_read_tail h head tail (Φ : val -> iProp Σ) :
    has_layout_loc h void* -> h ↦ val_of_loc head -∗ gc_tail head tail -∗
    (h ↦ val_of_loc head -∗ gc_tail head tail -∗ Φ (val_of_loc tail)) -∗
    WP UnOp (CastOp PtrOp) (IntOp u64)
        (use{IntOp u64} ((use{PtrOp} (Val h)) at{struct_gc_head} "_gc_prev"))%E {{ Φ }}.
  Proof.
    iIntros (Hh) "Hh [Hhead Htail] Hnext". iApply wp_operand.
    iApply (wp_read_link _ _ PreviousLink _ _ Hh with "Hh Hhead"). iIntros (v Hv) "Hh Hhead".
    iApply (wp_link_pointer _ _ _ _ Hv with "[] Htail"); first iApply valid_link.
    iIntros "Htail". by iApply ("Hnext" with "Hh [$Hhead $Htail]").
  Qed.
End Track.
