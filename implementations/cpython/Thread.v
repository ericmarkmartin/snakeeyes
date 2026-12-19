From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Nullary.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers ExceptionCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma thread_layout :
  ly_size struct__ts = 312%nat /\
  offset_of (sl_members struct__ts) "current_exception" = Some 112%nat.
Proof. done. Qed.

Definition exception_cell t := t at{struct__ts}ₗ "current_exception".
Definition exception_expr (a : loc) :=
  ((!{PtrOp} (Val a)) at{struct__ts} "current_exception")%E.

Section Cells.
  Context `{!refinedcG Σ}.

  (* The translation exposes the current thread's TLS cell as one
     location. All accesses below are relative to that fixed thread. *)
  Definition thread_cell tls t : iProp Σ :=
    (⌜has_layout_loc tls void*⌝ ∗ ∃ q, tls ↦{q} val_of_loc t)%I.

  Definition pending_cell t v : iProp Σ :=
    (loc_in_bounds t (ly_size struct__ts) ∗
      ⌜has_layout_loc (exception_cell t) void*⌝ ∗ exception_cell t ↦ v)%I.

  Lemma read_exception_address a t :
    has_layout_loc a void* -> loc_in_bounds t (ly_size struct__ts) -∗
    reads_ptr (a ↦ val_of_loc t) (exception_expr a) (exception_cell t).
  Proof.
    intros Ha. iIntros "#Ht !>" (Φ) "Ha HΦ".
    iPoseProof (read_local a t Ha) as "#Hlocal".
    rewrite /exception_expr. wp_bind.
    iApply ("Hlocal" with "Ha"). iIntros "Ha".
    iApply (wp_get_member with "Ht"); [apply val_to_of_loc|by eexists|].
    iNext. by iApply "HΦ".
  Qed.

  (* Storing a null pointer from a C argument can leave either supported
     encoding of NULL in the field. Preserve its original bytes. *)
  Lemma wp_read_exception a t v p (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> val_to_loc v = Some p ->
    a ↦ val_of_loc t -∗ pending_cell t v -∗
    (a ↦ val_of_loc t -∗ pending_cell t v -∗ Φ v) -∗
    WP (use{PtrOp} (exception_expr a))%E {{ Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha (#Ht & %Hlayout & Hcell) HΦ".
    iPoseProof (read_exception_address a t Ha with "Ht") as "#Haddr". wp_bind.
    iApply ("Haddr" with "Ha"). iIntros "Ha".
    iApply (wp_reference_load _ _ _ _ Hlayout Hv with "Hcell"). iIntros "Hcell".
    by iApply ("HΦ" with "Ha [$Ht $Hcell]").
  Qed.

  Lemma wps_write_exception a t v p v' p' s blocks Φ :
    has_layout_loc a void* -> val_to_loc v = Some p -> val_to_loc v' = Some p' ->
    a ↦ val_of_loc t -∗ pending_cell t v -∗
    (a ↦ val_of_loc t -∗ pending_cell t v' -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (exception_expr a <-{PtrOp} Val v'; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hv Hv') "Ha (#Ht & %Hlayout & Hcell) Hs".
    iPoseProof (read_exception_address a t Ha with "Ht") as "#Haddr". wps_bind.
    iApply ("Haddr" with "Ha"). iIntros "Ha".
    iPoseProof (forget_reference _ _ _ Hlayout Hv with "Hcell") as "Hcell".
    iApply (wps_store _ _ _ PtrOp with "Hcell"); first exact (val_to_loc_length _ (ex_intro _ _ Hv')).
    iIntros (_) "Hcell". by iApply ("Hs" with "Ha [$Ht $Hcell]").
  Qed.

  Lemma wp_is_null v (Φ : val -> iProp Σ) :
    val_to_loc v = Some NULL_loc ->
    Φ (i2v 1 i32) -∗ WP BinOp (EqOp i32) PtrOp PtrOp (Val v) (Val NULL_loc) {{ Φ }}.
  Proof.
    iIntros (Hv) "HΦ". iApply (wp_binop_det_pure (i2v 1 i32)); last by iNext.
    intros σ result. split.
    - inversion 1; simplify_eq => //.
      revert select (val_to_loc (val_of_loc NULL_loc) = _).
      rewrite val_to_of_loc. intros [= <-].
      revert select (heap_loc_eq _ _ _ = _). rewrite heap_loc_eq_NULL_NULL.
      intros [= <-]. revert select (val_of_Z _ _ _ = _).
      rewrite val_of_Z_bool. by intros [= <-].
    - intros ->. eapply CmpOpPP;
        [exact Hv|apply val_to_of_loc|apply heap_loc_eq_NULL_NULL|done|done].
  Qed.
End Cells.

Definition thread_blocks fn (a : loc) :=
  subst_stmt [("tstate", val_of_loc a)] <$> f_code fn.

Section Thread.
  Context `{!refinedcG Σ}.
  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.

  Definition thread_access tls t : iProp Σ :=
    (□ ∀ w err, runtime w err -∗ thread_cell tls t ∗ (thread_cell tls t -∗ runtime w err))%I.

  Definition thread_get (f t : loc) : iProp Σ :=
    (□ ∀ w err, reads_ptr (runtime w err) (Call (Val f) []) t)%I.

  (* Keep the caller's exact share when the TLS bytes must be
     returned to a surrounding memory assertion. *)
  Lemma wp_thread_load f tls t q :
    has_layout_loc tls void* ->
    fntbl_entry f (impl__PyThreadState_GET tls) -∗
    reads_ptr (tls ↦{q} val_of_loc t) (Call (Val f) []) t.
  Proof.
    intros Hlayout. iIntros "#Hfn !>" (Φ) "Hcell HΦ".
    iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc. iApply wps_return.
    by iApply "HΦ".
  Qed.

  Lemma wp__PyThreadState_GET f tls t :
    fntbl_entry f (impl__PyThreadState_GET tls) -∗ thread_access tls t -∗ thread_get f t.
  Proof.
    iIntros "#Hfn #Htls !>" (w err). iIntros "!>" (Φ) "Hw HΦ".
    iDestruct ("Htls" with "Hw") as "[[%Hlayout Hcell] Hclose]".
    iDestruct "Hcell" as (q) "Hcell".
    iPoseProof (wp_thread_load _ _ t q Hlayout with "Hfn") as "#Hread".
    iApply ("Hread" with "Hcell"). iIntros "Hcell".
    iApply "HΦ". iApply "Hclose". iSplit; first done. by iExists q.
  Qed.

  Lemma wp_thread_frame fn api (Φ : val -> iProp Σ) :
    f_args fn = [] -> f_local_vars fn = [("tstate", void*)] -> f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ a, a ↦|void*| -∗
      WPs Goto "#0" {{ thread_blocks fn a, λ v, a ↦|void*| ∗ Φ v }}) -∗
    WP Call (Val api) [] {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [] with "Hfn"); first apply val_to_of_loc.
    - rewrite Hargs. constructor.
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals _) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|a [|? ?]]; try discriminate. simpl.
      iDestruct "Hlocals" as "[Ha _]". iExists (λ v, (a ↦|void*| ∗ Φ v)%I).
      iSplitL; first by iApply "Hbody". iIntros (v) "[Ha HΦ]". by iFrame.
  Qed.

  Lemma wps_get_thread get t w err a s blocks Φ :
    thread_get get t -∗ runtime w err -∗ a ↦|void*| -∗
    (⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc t -∗ runtime w err -∗
      WPs s {{ blocks, Φ }}) -∗
    WPs (Val a <-{PtrOp} Call (Val get) []; s) {{ blocks, Φ }}.
  Proof.
    iIntros "#Hget Hw Ha Hs". wps_bind.
    iPoseProof ("Hget" $! w err) as "#Hread".
    iApply ("Hread" with "Hw"). iIntros "Hw".
    iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
    iIntros (Ha) "Ha". by iApply ("Hs" with "[] Ha Hw").
  Qed.

  Definition thread_forward (target get : loc) := impl_PyErr_Occurred target get.

  Lemma wp_thread_forward api target get t w err (Φ : val -> iProp Σ) :
    fntbl_entry api (thread_forward target get) -∗ thread_get get t -∗ runtime w err -∗
    (runtime w err -∗ WP call_ptr target t {{ Φ }}) -∗ WP Call (Val api) [] {{ Φ }}.
  Proof.
    iIntros "Hfn Hget Hw Hcall". iApply (wp_thread_frame with "Hfn"); try done.
    iIntros (a) "Ha". iApply wps_goto; [by rewrite /thread_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_get_thread with "Hget Hw Ha"). iIntros (Ha) "Ha Hw". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "(Hcall Hw)"). iIntros (r) "Hr". iApply wps_return.
    iFrame "Hr". by iApply (forget_pointer with "Ha").
  Qed.
End Thread.
