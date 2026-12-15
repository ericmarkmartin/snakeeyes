From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import Unary Branch Stack Reference.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers Thread Indicator ExceptionCode
  CFunctionClass CheckCallFrame.

Local Open Scope string_scope.

Definition check_edge {E} p (err : option E) :=
  if bool_decide (p = NULL_loc)
  then if err is Some _ then "#7" else "#3"
  else if err is Some _ then "#9" else "#13".

Section Check.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : check_symbols.
  Variable t : loc.

  Definition check_entries typ : iProp Σ :=
    (fntbl_entry (ck_occurred env) (impl__PyErr_Occurred typ) ∗
      fntbl_entry typ impl_Py_TYPE ∗ indicator_access runtime class t)%I.

  (* Only present results need a live storage witness. A null result
     may have either of the pointer representations that Caesium reads. *)
  Lemma wps_check_edge a b c d v p w err typ Φ :
    has_layout_loc a void* -> has_layout_loc c void* -> val_to_loc v = Some p ->
    check_entries typ -∗ (⌜p ≠ NULL_loc⌝ -∗ loc_in_bounds p 0) -∗
    a ↦ val_of_loc t -∗ c ↦ v -∗ runtime w err -∗
    (a ↦ val_of_loc t -∗ c ↦ v -∗ runtime w err -∗
      WPs Goto (check_edge p err) {{ check_blocks env a b c d, Φ }}) -∗
    WPs Goto "#0" {{ check_blocks env a b c d, Φ }}.
  Proof.
    iIntros (Ha Hc Hv) "(#Hread & #Htype & #Haccess) Hlive Ha Hc Hw Hnext".
    iPoseProof (wp__PyErr_Occurred with "Hread Htype Haccess") as "#Hget".
    iPoseProof ("Hget" $! w err) as "#Hindicator".
    check_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_reference_load _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
    rewrite /check_edge. case_bool_decide as Hnull.
    - subst p. iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      check_jump. wps_bind. iApply wp_left_operand. iApply wp_cast_int_null; first done. iNext.
      iApply wp_right_operand. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply ("Hindicator" with "Hw"). iIntros "Hw".
      destruct err as [e|].
      + iDestruct (indicator_bounds with "Haccess Hw") as "#Hb".
        iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[id Hid].
        iApply (wp_null_left with "[]"); first by iApply wp_if_precond_alloc.
        rewrite (bool_decide_false (indicator_target class w (Some e) = NULL_loc));
          last by rewrite /indicator_target /=; intros Heq; rewrite Heq in Hid.
        iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply ("Hnext" with "Ha Hc Hw").
      + iApply (wp_null_left with "[]"); first iApply wp_if_precond_null.
        rewrite (bool_decide_true (indicator_target class w None = NULL_loc)); last done.
        iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Ha Hc Hw").
    - iDestruct ("Hlive" with "[]") as "#Hp"; first done.
      destruct (val_of_to_loc _ _ Hv) as [->|[-> ->]]; last done.
      iApply (wp_test_nonnull with "Hp"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      check_jump. wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply ("Hindicator" with "Hw"). iIntros "Hw".
      destruct err as [e|].
      + iDestruct (indicator_bounds with "Haccess Hw") as "#Hb".
        iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[id Hid].
        iApply (wps_if_ptr _ _ _ _ _ _ _ (val_to_of_loc _) with "[]");
          first by iApply wp_if_precond_alloc.
        rewrite (bool_decide_true (indicator_target class w (Some e) ≠ NULL_loc));
          last by rewrite /indicator_target /=; intros Heq; rewrite Heq in Hid.
        by iApply ("Hnext" with "Ha Hc Hw").
      + iApply (wps_if_ptr _ _ _ _ _ _ _ (val_to_of_loc _) with "[]");
          first iApply wp_if_precond_null.
        rewrite (bool_decide_false (indicator_target class w None ≠ NULL_loc)); last by intros H; apply H.
        by iApply ("Hnext" with "Ha Hc Hw").
  Qed.

  Definition check_live : iProp Σ :=
    (□ ∀ p z w, owned p z -∗ runtime w None -∗ loc_in_bounds p 0)%I.

  Definition check_spec api : iProp Σ :=
    (□ ∀ fn v out after, new_ref_result runtime owned out after v -∗
      WP check_call api t fn v NULL_loc {{ r,
        ⌜r = v⌝ ∗ new_ref_result runtime owned out after v }})%I.

  (* A callback following the return-value and exception protocol
     reaches no diagnostics. Both representations of a null result
     are preserved, including their original bytes. *)
  Theorem wp__Py_CheckFunctionResult api typ :
    fntbl_entry api (check_body env) -∗ check_entries typ -∗ check_live -∗ check_spec api.
  Proof.
    iIntros "#Hfn #Hentries #Hlive !>" (fn v out w) "Hnew".
    iAssert (∃ p, ⌜val_to_loc v = Some p⌝ ∗
      ⌜check_edge p (pending out) = "#13" ∨ check_edge p (pending out) = "#7"⌝ ∗
      (⌜p ≠ NULL_loc⌝ -∗ loc_in_bounds p 0) ∗ runtime w (pending out) ∗
      (runtime w (pending out) -∗ new_ref_result runtime owned out w v))%I
      with "[Hnew]" as (p Hv Hedge) "(Hvalid & Hw & Hrestore)".
    { destruct out as [z|e].
      - iDestruct "Hnew" as "[Href Hw]". iDestruct "Href" as (p [Hv Hnz]) "Hz".
        have Hnonnull : p ≠ NULL_loc by intros ->.
        iDestruct ("Hlive" with "Hz Hw") as "#Hp". iExists p. iSplit; first done.
        iSplit; first by iPureIntro; left; rewrite /check_edge bool_decide_false.
        iFrame. iSplit; first by iIntros "_"; iApply "Hp". iIntros "$". iExists p. by iFrame.
      - iDestruct "Hnew" as "[%Hv Hw]". iExists NULL_loc. iSplit; first done.
        iSplit; first by iPureIntro; right; rewrite /check_edge bool_decide_true.
        iFrame. iSplit; first by iIntros (H); exfalso; apply H. by iIntros "$". }
    iApply (wp_check_frame _ _ _ _ _ _ _ _ Hv with "Hfn").
    iIntros (a b c d Ha Hb Hc Hd) "Ha Hb Hc Hd".
    iApply (wps_check_edge _ _ _ _ _ _ _ _ _ _ Ha Hc Hv with "Hentries Hvalid Ha Hc Hw").
    iIntros "Ha Hc Hw". iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_pointer _ _ Hd with "Hd") as "Hd".
    iDestruct ("Hrestore" with "Hw") as "Hnew".
    destruct Hedge as [Hedge|Hedge]; rewrite Hedge; check_jump.
    all: check_jump; wps_bind; iApply (wp_reference_load _ _ _ _ Hc Hv with "Hc"); iIntros "Hc";
      iPoseProof (forget_reference _ _ _ Hc Hv with "Hc") as "Hc"; iApply wps_return; by iFrame.
  Qed.
End Check.
