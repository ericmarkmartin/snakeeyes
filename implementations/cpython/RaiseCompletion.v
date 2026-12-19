From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeAdequacy NativeTable
  NativeInspect NativeFraming NativeActivation NativeFields NativeFieldUpdate.
From SnakeEyes.CPython Require Import ExceptionCode ReleaseCode ReferenceWrappers Thread Raised.

Local Open Scope Z_scope.

(* The runtime chooses an owned exception. Its thread is clear on
   entry, so Py_XDECREF must return without calling Py_DECREF. *)
Definition setter_body (xdecref : addr) := impl__PyErr_SetRaisedException (fn_loc xdecref).
Definition setter_link (set xdec dec : addr) (σ : state) :=
  σ.(st_fntbl) !! set = Some (setter_body xdec) ∧
  σ.(st_fntbl) !! xdec = Some (impl_Py_XDECREF (fn_loc dec)).

Definition setter_call (set : addr) (t error : loc) :=
  invoke_c set (pair_values t error).

Lemma wp_clear_to_raised `{!refinedcG Σ} set xdec dec t error u :
  val_to_loc u = Some NULL_loc ->
  fntbl_entry (fn_loc set) (setter_body xdec) -∗
  fntbl_entry (fn_loc xdec) (impl_Py_XDECREF (fn_loc dec)) -∗
  pending_cell t u -∗
  WP setter_call set t error {{ _, pending_cell t (val_of_loc error) }}.
Proof.
  iIntros (Hu) "Hset Hdec Hcell".
  iApply (wp_replace_pending_cell _ _ _ _ _ _ _ _ Hu (val_to_of_loc error) with "Hset Hcell").
  iIntros "Hcell".
  iApply (wp_nullable_reference _ _ _ _ _ Hu with "Hdec []"); first iApply wp_if_precond_null.
  by rewrite decide_True.
Qed.

(* Keep the observation of the setter's write separate from the
   observation of the borrowed argument after all suspended returns. *)
Definition writes_pending (call : runtime_expr) (σ : state) base t error u :=
  ∀ Σ (G : refinedcG Σ), native_functions_at σ.(st_fntbl) -∗ frozen_cells base -∗
    pending_cell t u -∗
    WP call {{ _, pending_cell t (val_of_loc error) ∗ frozen_cells base }}.

Theorem write_adequate call t error σ base start next pre u rest arg data :
  length pre = 112%nat -> length (pre ++ u ++ rest) = ly_size ExceptionCode.struct__ts ->
  has_layout_loc (exception_cell t) void* ->
  writes_pending call σ base t error u -> heap_state_invariant base ->
  alloc_new_blocks base HeapAlloc [t;arg] [pre ++ u ++ rest;data] start ->
  activation start σ.(st_heap) next ->
  adequate (Λ:=c_lang) NotStuck call σ
    (λ _ τ, τ.(st_fntbl) = σ.(st_fntbl) ∧
      field_bytes τ.(st_heap) (exception_cell t) (val_of_loc error) ∧
      next (λ _, bytes_at arg data) (val_of_loc NULL_loc) τ ∧
      NativeFraming.extends_heap base τ.(st_heap)).
Proof.
  intros Hpre Hlen Hl Hwrite Hb Ha Hlive.
  apply adequate_table.
  refine (borrowed_observations nativeΣ _ _ _ _ _ _ _ _
    (λ _ τ, field_bytes τ.(st_heap) (exception_cell t) (val_of_loc error))
    (λ _, bytes_at arg data) (λ _, val_of_loc NULL_loc) Hb Ha Hlive _).
  intros G. iIntros "[(Ht & Hfree) [(Harg & _) _]] #Htable Hprev".
  iDestruct (heap_mapsto_loc_in_bounds with "Ht") as "#Hbounds".
  iEval (rewrite !heap_mapsto_app Hpre) in "Ht". iDestruct "Ht" as "(_ & Hcell & _)".
  iApply (wp_wand with "[Hcell Hprev]").
  { iApply (Hwrite nativeΣ G with "Htable Hprev").
    iFrame "Hcell". iSplit; last done. by rewrite -Hlen. }
  iIntros (v) "[(_ & _ & Hcell) $]". iSplit.
  - iIntros (τ) "[Hheap _]".
    iDestruct (inspect_private with "Hheap Hcell") as %Hread.
    iDestruct (inspect_kind with "Hheap Hfree") as %Hkind.
    iPureIntro. split; first done. exists HeapAlloc. split; [|discriminate].
    exact (offset_kind _ _ _ 112 Hkind).
  - iIntros (τ) "Hstate". by iApply (observe_bytes with "Hstate Harg").
Qed.

Lemma setter_writes set xdec dec t error u σ base :
  val_to_loc u = Some NULL_loc -> setter_link set xdec dec σ ->
  writes_pending (setter_call set t error) σ base t error u.
Proof.
  intros Hu [Hset Hdec] Σ G. iIntros "#Htable Hprev Hcell".
  iDestruct (native_entry _ _ _ Hset with "Htable") as "#Hset".
  iDestruct (native_entry _ _ _ Hdec with "Htable") as "#Hdec".
  iFrame "Hprev". by iApply (wp_clear_to_raised _ _ _ _ _ _ Hu with "Hset Hdec").
Qed.

Theorem setter_adequate set xdec dec t error σ base start next pre u rest arg data :
  length pre = 112%nat -> length (pre ++ u ++ rest) = ly_size ExceptionCode.struct__ts ->
  val_to_loc u = Some NULL_loc -> has_layout_loc (exception_cell t) void* ->
  setter_link set xdec dec σ -> heap_state_invariant base ->
  alloc_new_blocks base HeapAlloc [t;arg] [pre ++ u ++ rest;data] start ->
  activation start σ.(st_heap) next ->
  adequate (Λ:=c_lang) NotStuck (setter_call set t error) σ
    (λ _ τ, τ.(st_fntbl) = σ.(st_fntbl) ∧
      field_bytes τ.(st_heap) (exception_cell t) (val_of_loc error) ∧
      next (λ _, bytes_at arg data) (val_of_loc NULL_loc) τ ∧
      NativeFraming.extends_heap base τ.(st_heap)).
Proof.
  intros Hpre Hlen Hu Hl Hlink.
  exact (write_adequate _ _ _ _ _ _ _ _ _ _ _ _ Hpre Hlen Hl
    (setter_writes _ _ _ _ _ _ _ _ Hu Hlink)).
Qed.
