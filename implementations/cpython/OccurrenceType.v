From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeCells NativeSteps
  NativeFocus NativeStart NativeLocals NativePointerSteps NativePairWP NativePaths NativeWordSpace
  NativeFields NativeFraming NativeReclaim NativeReadOnly NativeReply.
From SnakeEyes.CPython Require Import ExceptionCode PendingFields OccurrenceLabels.

Lemma pointer_field_grows h t l a :
  extends_heap h t -> pointer_field h l a -> pointer_field t l a.
Proof.
  intros Hgrow (Hl & Hb & Hf). split; first done. split; first by eapply growing_bounds.
  exact (fields_grow _ _ (proj1 Hgrow) (proj1 (proj2 Hgrow)) l _ Hf).
Qed.

Lemma one_pointer args obj h :
  Forall2 has_layout_loc args [void*] -> readable args [val_of_loc obj] h ->
  ∃ a, args = [a] ∧ has_layout_loc a void* ∧ stack_bytes a (val_of_loc obj) 0 h.(hs_heap).
Proof.
  intros Ha Hr. inversion Ha as [|a ls ? ? Hl Hnil]; subst. inversion Hnil; subst.
  inversion Hr; subst. by exists a.
Qed.

(* Py_TYPE is called from the nonempty branch of _PyErr_Occurred.
   The address chosen for its argument is independent of the caller. *)
Section Class.
  Context {W Id : Type}.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable w : W.
  Variable err : option Id.
  Variable finite : bool.

  Theorem read_class K at_type obj cls σ :
    σ.(st_fntbl) !! at_type = Some impl_Py_TYPE ->
    heap_state_invariant σ.(st_heap) -> pointer_field σ.(st_heap) (type_cell obj) cls ->
    (finite = true -> word_space σ.(st_heap) 1) ->
    follows imports w err finite (read_exit σ (plug K (of_val (val_of_loc cls))))
      (plug K (invoke_c at_type [val_of_loc obj])) σ.
  Proof.
    intros Hfn Hvalid Hfield Hroom.
    refine (read_arguments imports w err finite K at_type impl_Py_TYPE [val_of_loc obj] σ 0 _ Hfn eq_refl
      ltac:(repeat constructor) ltac:(repeat constructor) Hvalid Hroom _).
    intros args hs Ha Hr Hgrow _ Hclose.
    destruct (one_pointer _ obj _ Ha Hr) as (a & -> & Hl & Harg).
    destruct (pointer_field_grows _ _ _ _ Hgrow Hfield) as (Hlayout & Hb & Htype & _).
    destruct (Hclose _ (read_only_self _ (proj2 (proj2 Hgrow)))) as (out & Hfree & Hout).
    eapply Advance; last exact (read_finish _ _ _ _ σ _ out Hout).
    refine (DoStep _ _ _ K _ _ _ _ _ _ (type_start a (entry_state σ hs)) _).
    refine (read_member_in _ _ _ (StmtCtx ReturnCtx (type_frame a) :: K)
      a obj (i2v 8 size_t) 8 cls (entry_state σ hs) _ _ eq_refl Hl Harg Hlayout Hb Htype _).
    refine (DoStep _ _ _ K _ _ _ _ _ _
      (close_reduction _ (val_of_loc cls) _ _ Hfree) _). apply AtRest.
  Qed.
End Class.
