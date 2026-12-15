From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers GCAllocCode.

Section Malloc.
  Context `{!refinedcG Σ}.

  Lemma wp_int_gt (v u : val) it n m (Φ : val -> iProp Σ) :
    val_to_Z v it = Some n -> val_to_Z u it = Some m ->
    ▷ Φ (i2v (bool_to_Z (bool_decide (n > m))) i32) -∗
    WP BinOp (GtOp i32) (IntOp it) (IntOp it) (Val v) (Val u) {{ Φ }}.
  Proof.
    iIntros (Hv Hu) "H".
    iApply (wp_binop_det_pure (i2v (bool_to_Z (bool_decide (n > m))) i32)); last done.
    intros σ result. split.
    - inversion 1; simplify_eq/=.
      all: try match goal with H : val_of_Z _ _ None = Some _ |- _ =>
        rewrite val_of_Z_bool in H; congruence end.
    - intros ->. eapply RelOpII; [|exact Hv|exact Hu|apply val_of_Z_bool]. done.
  Qed.

  Definition malloc_result (R : loc -> iProp Σ) (v : val) :=
    (∃ mem, ⌜val_to_loc v = Some mem⌝ ∗ R mem)%I.

  (* On the pinned build, tp is not consulted. Preserve the allocator's
     actual result, including NULL, and its resources. *)
  Theorem wp__PyObject_MallocWithType api malloc (tp : loc) v n R :
    val_to_Z v u64 = Some n ->
    fntbl_entry api (impl__PyObject_MallocWithType malloc) -∗
    WP Call (Val malloc) [Val v] {{ malloc_result R }} -∗
    WP Call (Val api) [Val tp;Val v] {{ malloc_result R }}.
  Proof.
    iIntros (Hv) "Hapi Hmalloc". have Hlen := val_to_Z_length _ _ _ Hv.
    iApply (wp_call (val_of_loc api) [val_of_loc tp;v] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|]. constructor; [done|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlocal.
      destruct locals as [|tmp [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "[Htmp _]".
      iExists (λ r, (a ↦|void*| ∗ b ↦|it_layout u64| ∗ tmp ↦|void*| ∗ malloc_result R r)%I).
      iSplitL; last first. { iIntros (r) "(Ha & Hb & Htmp & Hpost)". by iFrame. }
      iApply wps_goto; first by rewrite lookup_fmap /=.
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hmalloc"). iIntros (r) "Hresult".
      iDestruct "Hresult" as (mem Hr) "HR".
      iApply (wps_store _ _ _ PtrOp with "Htmp");
        first exact (val_to_loc_length _ (ex_intro _ _ Hr)).
      iIntros (Htmp) "Htmp". wps_bind.
      iApply (wp_reference_load _ _ _ _ Htmp Hr with "Htmp"). iIntros "Htmp". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
      iPoseProof (forget_reference _ _ _ Htmp Hr with "Htmp") as "Htmp".
      iFrame "Ha Hb Htmp". iExists mem. by iFrame.
  Qed.
End Malloc.
