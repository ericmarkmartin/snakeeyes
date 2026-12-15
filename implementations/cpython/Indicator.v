From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch Exception.
From SnakeEyes.CPython Require Import Fields SizeDispatch ExceptionCode Thread.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Indicator.
  Context `{!refinedcG Σ}.
  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable exception_type : W -> E -> loc.

  Definition indicator_target w err := default NULL_loc (exception_type w <$> err).

  (* The caller returns the exact header it borrowed. The pointer is chosen
     by the lender, outside both uses of [indicator_view]. *)
  Definition indicator_view t w (err : option E) (p : loc) : iProp Σ :=
    match err with
    | Some e => pending_cell t (val_of_loc p) ∗
        object_type p (exception_type w e) ∗ loc_in_bounds (exception_type w e) 0
    | None => ∃ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ pending_cell t v
    end%I.

  Definition indicator_access t : iProp Σ :=
    (□ ∀ w err, runtime w err -∗ ∃ p, indicator_view t w err p ∗
      (indicator_view t w err p -∗ runtime w err))%I.

  Definition indicator_get f t : iProp Σ :=
    (□ ∀ w err, reads_ptr (runtime w err) (call_ptr f t) (indicator_target w err))%I.

  Lemma indicator_bounds t w e :
    indicator_access t -∗ runtime w (Some e) -∗ loc_in_bounds (exception_type w e) 0.
  Proof.
    iIntros "#Haccess Hw". iDestruct ("Haccess" with "Hw") as (p) "[Hview _]".
    by iDestruct "Hview" as "(_ & _ & $)".
  Qed.

  Local Ltac indicator_jump :=
    iApply wps_goto; [by rewrite /pointer_blocks lookup_fmap /=|iNext];
    rewrite /subst_stmt /subst_l /subst /=.

  Lemma wp_indicator_cast (e : expr) (Φ : val -> iProp Σ) :
    WP e {{ v, WP UnOp (CastOp PtrOp) PtrOp (Val v) {{ Φ }} }} -∗
    WP UnOp (CastOp PtrOp) PtrOp e {{ Φ }}.
  Proof. iIntros "He". wp_bind. done. Qed.

  Lemma wp__PyErr_Occurred f get_type t :
    fntbl_entry f (impl__PyErr_Occurred get_type) -∗ fntbl_entry get_type impl_Py_TYPE -∗
    indicator_access t -∗ indicator_get f t.
  Proof.
    iIntros "#Hfn #Htype #Haccess !>" (w err). iIntros "!>" (Φ) "Hw HΦ".
    iDestruct ("Haccess" with "Hw") as (p) "[Hview Hclose]".
    iApply (wp_pointer_blocks "tstate" with "Hfn"); try done.
    iIntros (a Ha) "Ha". indicator_jump. wps_bind. iApply wp_left_operand.
    destruct err as [e|].
    - iDestruct "Hview" as "(Hcell & Hobj & #Hbounds)".
      iDestruct (field_bounds with "Hobj") as "#Hp".
      iApply (wp_read_exception _ _ _ _ _ Ha (val_to_of_loc p) with "Ha Hcell").
      iIntros "Ha Hcell". iApply (wp_test_nonnull with "Hp").
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. indicator_jump. indicator_jump.
      wps_bind. iApply wp_indicator_cast. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply wp_indicator_cast.
      iApply (wp_read_exception _ _ _ _ _ Ha (val_to_of_loc p) with "Ha Hcell").
      iIntros "Ha Hcell". iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iPoseProof (wp_Py_TYPE _ p (exception_type w e) with "Htype") as "#Hread".
      iApply ("Hread" with "Hobj"). iIntros "Hobj".
      iApply wp_cast_loc; first apply val_to_of_loc. iNext. iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iApply "HΦ". iApply "Hclose". by iFrame.
    - iDestruct "Hview" as (v Hv) "Hcell".
      iApply (wp_read_exception _ _ _ _ _ Ha Hv with "Ha Hcell").
      iIntros "Ha Hcell". iApply (wp_is_null _ _ Hv).
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. indicator_jump.
      iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      iApply "HΦ". iApply "Hclose". iExists v. by iFrame.
  Qed.

  Lemma wp_PyErr_Occurred api current get get_type t :
    fntbl_entry api (impl_PyErr_Occurred current get) -∗
    fntbl_entry current (impl__PyErr_Occurred get_type) -∗ fntbl_entry get_type impl_Py_TYPE -∗
    thread_get runtime get t -∗ indicator_access t -∗ occurred_spec runtime exception_type api.
  Proof.
    iIntros "#Hapi #Hcurrent #Htype #Hget #Haccess !>" (w err) "Hw".
    iPoseProof (wp__PyErr_Occurred current get_type t with "Hcurrent Htype Haccess") as "#Hread".
    iApply (wp_thread_forward with "Hapi Hget Hw"). iIntros "Hw".
    iPoseProof ("Hread" $! w err) as "#Hoccurred".
    iApply ("Hoccurred" with "Hw"). iIntros "Hw".
    iSplit; last done. destruct err as [e|]; last by iPureIntro; apply val_to_of_loc.
    iDestruct (indicator_bounds with "Haccess Hw") as "#Hb".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hmin _].
    rewrite /min_alloc_start in Hmin. iPureIntro. split; first apply val_to_of_loc. lia.
  Qed.
End Indicator.
