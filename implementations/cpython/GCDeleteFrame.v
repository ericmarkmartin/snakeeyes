From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields GCType GCPreHeader GCControlState GCObserveCode GCDeleteCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record delete_env := DeleteEnv {
  object_free : loc;
  check_tracked : loc;
  pre_size : loc;
  check_flags : loc;
  delete_as_gc : loc;
  list_remove : loc
}.

Definition delete_body e d :=
  impl_PyObject_GC_Del (object_free d) (check_tracked d) (pre_size d)
    (delete_as_gc d) (list_remove d) (get_state e).

Lemma delete_helpers e d :
  impl__PyType_PreHeaderSize (check_flags d) = GCNewCode.impl__PyType_PreHeaderSize (check_flags d) /\
  impl__PyType_HasFeature = GCNewCode.impl__PyType_HasFeature /\
  impl__Py_AS_GC = GCTrackCode.impl__Py_AS_GC /\
  impl__PyObject_GC_IS_TRACKED (delete_as_gc d) =
    GCObserveCode.impl__PyObject_GC_IS_TRACKED (delete_as_gc d) /\
  impl_get_gc_state (current_interpreter e) = GCControlCode.impl_get_gc_state (current_interpreter e) /\
  impl__PyInterpreterState_GET (current_thread e) = GCControlCode.impl__PyInterpreterState_GET (current_thread e) /\
  impl__PyThreadState_GET (gc_tls e) = GCControlCode.impl__PyThreadState_GET (gc_tls e).
Proof. done. Qed.

Record delete_frame := DeleteFrame {
  op_slot : loc;
  prefix_slot : loc;
  header_slot : loc;
  state_slot : loc
}.

Definition delete_blocks e d f :=
  subst_stmt [("op", val_of_loc (op_slot f)); ("presize", val_of_loc (prefix_slot f));
    ("g", val_of_loc (header_slot f)); ("gcstate", val_of_loc (state_slot f))]
     <$> f_code (delete_body e d).

Definition storage_base p flags := p offset{it_layout u8}ₗ (- preheader_size flags).

Section Delete.
  Context `{!refinedcG Σ}.

  Definition delete_entries e d api : iProp Σ :=
    (fntbl_entry api (delete_body e d) ∗ state_entries e ∗
     fntbl_entry (pre_size d) (impl__PyType_PreHeaderSize (check_flags d)) ∗
     fntbl_entry (check_flags d) impl__PyType_HasFeature ∗
     fntbl_entry (check_tracked d) (impl__PyObject_GC_IS_TRACKED (delete_as_gc d)) ∗
     fntbl_entry (delete_as_gc d) impl__Py_AS_GC)%I.

  Definition delete_post f (Φ : val -> iProp Σ) v :=
    (op_slot f ↦|void*| ∗ prefix_slot f ↦|it_layout u64| ∗
     header_slot f ↦|void*| ∗ state_slot f ↦|void*| ∗ Φ v)%I.

  Lemma wp_delete_frame e d api p Φ :
    fntbl_entry api (delete_body e d) -∗
    (∀ f, ⌜has_layout_loc (op_slot f) void*⌝ -∗ op_slot f ↦ val_of_loc p -∗
      prefix_slot f ↦|it_layout u64| -∗ header_slot f ↦|void*| -∗ state_slot f ↦|void*| -∗
      WPs Goto "#0" {{ delete_blocks e d f, delete_post f Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hapi Hnext".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|g [|s [|? ?]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hb & Hg & Hs & _)".
      set f := DeleteFrame a b g s. iExists (delete_post f Φ). iSplitL.
      + by iApply ("Hnext" $! f with "[] Ha Hb Hg Hs").
      + iIntros (v) "(Ha & Hb & Hg & Hs & Hpost)". by iFrame.
  Qed.

  (* Keep the full type word through the read so it can become part
     of the exact byte block returned to the allocator. *)
  Definition delete_type p ty : iProp Σ :=
    (loc_in_bounds p (ly_size struct__object) ∗
      ⌜has_layout_loc (p +ₗ 8) void*⌝ ∗ (p +ₗ 8) ↦ val_of_loc ty)%I.

  Lemma wp_delete_prefix d a p ty flags (Φ : val -> iProp Σ) :
    has_layout_loc a void* ->
    fntbl_entry (pre_size d) (impl__PyType_PreHeaderSize (check_flags d)) -∗
    fntbl_entry (check_flags d) impl__PyType_HasFeature -∗
    a ↦ val_of_loc p -∗ delete_type p ty -∗ collector_flags ty flags -∗
    (∀ v, ⌜val_to_Z v u64 = Some (preheader_size flags)⌝ -∗
      a ↦ val_of_loc p -∗ delete_type p ty -∗ collector_flags ty flags -∗ Φ v) -∗
    WP Call (Val (pre_size d))
      [@{expr} use{PtrOp} ((UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))) at{struct__object} "ob_type")]
      {{ Φ }}.
  Proof.
    iIntros (Ha) "Hsize Htest Ha (#Hb & %Halign & Htype) Hflags Hnext".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ p Ha) as "#Hread".
    wp_bind. iApply ("Hread" with "Ha"). iIntros "Ha". wp_bind.
    iApply wp_cast_loc; first apply val_to_of_loc. iNext. wp_bind.
    iApply (wp_get_member _ _ p struct__object "ob_type" with "Hb"); [apply val_to_of_loc|by eexists|].
    iNext. iApply (wp_deref with "Htype");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Htype". rewrite mem_cast_id_loc.
    iPoseProof (wp__PyType_PreHeaderSize with "Hsize Htest Hflags") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hflags]".
    iApply ("Hnext" with "[] Ha [Htype] Hflags"); first done. by iFrame "Hb Htype".
  Qed.
End Delete.
