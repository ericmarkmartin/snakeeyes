From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls.
From SnakeEyes.CAPI Require Import Unary Branch Stack Reference.
From SnakeEyes.CPython Require Import TruthDispatch ReferenceWrappers ReferenceTemps
  RichFrame RichModel RichInvoke.

Local Open Scope string_scope.

Definition rd_value {O E} (out : api_result O E) :=
  match out with Returned z => Returned (Some z) | Raised e => Raised e end.

Section Result.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable slots : rich_slots W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable env : rich_symbols.
  Local Notation declined := (not_implemented model).

  Definition rd_reply (out : api_result O E) mid result after :=
    match out with
    | Returned z => rd_consume model slots z mid result after
    | Raised e => result = Raised e ∧ after = mid
    end.

  Definition rd_singleton : iProp Σ :=
    ((□ ∀ w err, valid_pointer (runtime w err) (rd_declined env)) ∗
      □ ∀ r z w,
        let P := (owned r z ∗ runtime w None)%I in
        valid_pointer P r ∗
        (P -∗ ⌜identical model z declined = bool_decide (r.2 = (rd_declined env).2)⌝))%I.

  Definition rd_drop_spec : iProp Σ :=
    (□ ∀ r z w, ⌜identical model z declined = true⌝ -∗
      owned r z -∗ runtime w None -∗ WP call_ptr (rd_drop env) r {{ _,
        ∃ after, ⌜rd_discard slots z None w after⌝ ∗ runtime after None }})%I.

  Lemma wp_rd_null_ne v p (Φ : val -> iProp Σ) :
    val_to_loc v = Some NULL_loc -> loc_in_bounds p 0 -∗
    Φ (i2v 1 i32) -∗ WP BinOp (NeOp i32) PtrOp PtrOp (Val v) (Val p) {{ Φ }}.
  Proof.
    iIntros (Hv) "#Hp HΦ". iApply (wp_binop_det (i2v 1 i32)). iIntros (σ) "Hσ".
    iDestruct (loc_in_bounds_to_heap_loc_in_bounds with "Hp Hσ") as %Hbounds.
    have Heq := heap_loc_eq_alloc_NULL _ _ Hbounds. rewrite heap_loc_eq_symmetric in Heq.
    iApply fupd_mask_intro; first done. iIntros "HE".
    iSplit; last first. { iNext. iMod "HE". by iFrame. }
    iPureIntro. split.
    - inversion 1; simplify_eq => //.
      revert select (val_to_loc (val_of_loc p) = _).
      rewrite val_to_of_loc. intros [= <-].
      revert select (heap_loc_eq _ _ _ = _). rewrite Heq. intros [= <-].
      revert select (val_of_Z _ _ _ = _). rewrite val_of_Z_bool. by intros [= <-].
    - intros ->. eapply CmpOpPP; [exact Hv|apply val_to_of_loc|exact Heq|done|done].
  Qed.

  Lemma wp_rd_object_ne r z w (Φ : val -> iProp Σ) :
    rd_singleton -∗ owned r z -∗ runtime w None -∗
    (owned r z -∗ runtime w None -∗ Φ (rd_word (negb (identical model z declined)))) -∗
    WP BinOp (NeOp i32) PtrOp PtrOp (Val r) (Val (rd_declined env)) {{ Φ }}.
  Proof.
    iIntros "[#Hdeclined #Howned] Hz Hw Hnext".
    iDestruct ("Howned" $! r z w) as "[#Hvalid Heq]".
    iDestruct ("Heq" with "[$Hz $Hw]") as %Heq.
    iPoseProof ("Hdeclined" $! w None) as "#Hlive".
    iAssert (loc_in_bounds r 0) as "#Hbr".
    { iDestruct ("Hvalid" with "[$Hz $Hw]") as "[$ _]". }
    iAssert (loc_in_bounds (rd_declined env) 0) as "#Hbd".
    { iDestruct ("Hlive" with "Hw") as "[$ _]". }
    iApply (wp_ptr_relop with "Hbr Hbd");
      [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool|done|].
    iSplit. { iDestruct ("Hvalid" with "[$Hz $Hw]") as "[_ $]". }
    iSplit. { iDestruct ("Hlive" with "Hw") as "[_ $]". }
    iNext. rewrite Heq negb_bool_decide_eq. by iApply ("Hnext" with "Hz Hw").
  Qed.

  Lemma wps_rd_return s f v r Φ :
    has_layout_loc (rd_res f) void* -> val_to_loc v = Some r ->
    rd_res f ↦ v -∗ (rd_res f ↦|void*| -∗ Φ v) -∗
    WPs Goto (rd_return s) {{ rd_blocks env f, Φ }}.
  Proof.
    iIntros (Hr Hv) "Hr Hnext".
    iApply (wps_goto _ _ _ (Return (use{PtrOp} (Val (rd_res f))))%E); first by destruct s.
    iNext. wps_bind. iApply (wp_reference_load _ _ _ _ Hr Hv with "Hr"). iIntros "Hr".
    iApply wps_return. iApply "Hnext". by iApply (forget_reference _ _ _ Hr Hv with "Hr").
  Qed.

  Lemma wps_rd_decline s f r z w Φ :
    has_layout_loc (rd_res f) void* -> identical model z declined = true ->
    rd_drop_spec -∗ owned r z -∗ runtime w None -∗ rd_res f ↦ val_of_loc r -∗
    (∀ after, ⌜rd_discard slots z None w after⌝ -∗ runtime after None -∗ rd_res f ↦|void*| -∗
      WPs Goto (rd_next s) {{ rd_blocks env f, Φ }}) -∗
    WPs Goto (rd_decline s) {{ rd_blocks env f, Φ }}.
  Proof.
    iIntros (Hr Hsame) "#Hdrop Hz Hw Hr Hnext".
    iApply (wps_goto _ _ _ (Goto (rd_release s))); first by destruct s. iNext.
    iApply (wps_goto _ _ _ (expr: release_local (rd_drop env) (rd_res f); Goto (rd_next s))%E);
      first by destruct s. iNext.
    iPoseProof ("Hdrop" with "[] Hz Hw") as "Hcall"; first done.
    iApply (wps_release_local _ _ _ _ _ _ _ Hr with "Hr Hcall").
    iIntros "Hr Hout". iDestruct "Hout" as (after Hrelease) "Hw".
    by iApply ("Hnext" with "[] Hw Hr").
  Qed.

  (* A NULL callback result propagates directly with its exception.
     The sole path that continues consumes a strong NotImplemented. *)
  Lemma wps_rd_result s f v out mid Φ :
    rd_singleton -∗ rd_drop_spec -∗ new_ref_result runtime owned out mid v -∗
    rd_res f ↦|void*| -∗
    ((⌜rd_reply out mid (rd_value out) mid⌝ -∗ new_ref_result runtime owned out mid v -∗
       rd_res f ↦|void*| -∗ Φ v) ∧
     (∀ after, ⌜rd_reply out mid (Returned None) after⌝ -∗ runtime after None -∗
       rd_res f ↦|void*| -∗ WPs Goto (rd_next s) {{ rd_blocks env f, Φ }})) -∗
    WPs (Val (rd_res f) <-{PtrOp} Val v; rd_compare_result env s f) {{ rd_blocks env f, Φ }}.
  Proof.
    iIntros "#Hsingleton #Hdrop Hresult Hr Hnext".
    destruct out as [z|e].
    - iDestruct "Hresult" as "[Href Hw]". iDestruct "Href" as (r [Hv Hnz]) "Hz".
      destruct (val_of_to_loc _ _ Hv) as [->|[-> ->]]; last done.
      iApply (wps_store _ _ _ PtrOp with "Hr"); first apply val_of_loc_n_length.
      iIntros (Hr) "Hr". rewrite /rd_compare_result. wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr".
      iApply (wp_rd_object_ne with "Hsingleton Hz Hw"). iIntros "Hz Hw".
      iApply wps_if; first apply i2v_bool_Some.
      destruct (identical model z declined) eqn:Hid.
      + iDestruct "Hnext" as "[_ Hnext]".
        iApply (wps_rd_decline _ _ _ _ _ _ Hr Hid with "Hdrop Hz Hw Hr").
        iIntros (after Hrelease) "Hw Hr".
        iApply ("Hnext" with "[] Hw Hr"). iPureIntro. by rewrite /rd_reply /rd_consume Hid.
      + iDestruct "Hnext" as "[Hnext _]".
        iApply (wps_rd_return s f _ _ _ Hr Hv with "Hr"). iIntros "Hr".
        iApply ("Hnext" with "[] [Hz Hw] Hr").
        * iPureIntro. by rewrite /rd_reply /rd_consume Hid.
        * iFrame "Hw". iExists r. by iFrame.
    - iDestruct "Hresult" as "[%Hv Hw]".
      iDestruct "Hnext" as "[Hnext _]".
      iDestruct "Hsingleton" as "[#Hdeclined _]".
      iPoseProof ("Hdeclined" $! mid (Some e)) as "#Hlive".
      iAssert (loc_in_bounds (rd_declined env) 0) as "#Hbd".
      { iDestruct ("Hlive" with "Hw") as "[$ _]". }
      iApply (wps_store _ _ _ PtrOp with "Hr"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
      iIntros (Hr) "Hr". rewrite /rd_compare_result. wps_bind. iApply wp_left_operand.
      iApply (wp_reference_load _ _ _ _ Hr Hv with "Hr"). iIntros "Hr".
      iApply (wp_rd_null_ne _ _ _ Hv with "Hbd"). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_rd_return s f _ _ _ Hr Hv with "Hr"). iIntros "Hr".
      by iApply ("Hnext" with "[] [$Hw] Hr").
  Qed.
End Result.
