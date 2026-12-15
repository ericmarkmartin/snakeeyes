From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.CAPI Require Import Unary Indexed Reference Array.
From SnakeEyes.CPython Require Import Fields IndexedCode
  IndexBounds IndexFields IndexLoans IndexError IndexRead IndexBorrow.

Local Open Scope string_scope.

Section ListRetain.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Local Notation loans := (array_loans model runtime receiver live address).
  Local Notation heap := (array_heap model runtime receiver live address).
  Local Notation post := (array_read_post model runtime receiver owned_ref live address).
  Local Notation deps := (index_dependencies model runtime receiver live address).

  (* The internal _Py_NewRef call is made only on a live, non-NULL
     element with no pending exception. *)
  Definition retain_item (api : loc) : iProp Σ :=
    (□ ∀ w x, ⌜borrowed live address w (Some x) (val_of_loc (address w x))⌝ -∗
      runtime w None -∗ WP call_ptr api (address w x)
        {{ v, ⌜v = val_of_loc (address w x)⌝ ∗ owned_ref (address w x) x ∗ runtime w None }})%I.

  Definition retained (w : W) (item : option O) (v : val) : iProp Σ :=
    match item with
    | None => ⌜v = val_of_loc NULL_loc⌝
    | Some x => ⌜v = val_of_loc (address w x)⌝ ∗ ⌜borrowed live address w (Some x) v⌝ ∗
        loc_in_bounds (address w x) 0 ∗ owned_ref (address w x) x
    end%I.

  Local Lemma wp_cast_operand (e : expr) (Φ : val -> iProp Σ) :
    WP e {{ v, WP UnOp (CastOp PtrOp) PtrOp (Val v) {{ Φ }} }} -∗
    WP UnOp (CastOp PtrOp) PtrOp e {{ Φ }}.
  Proof. iIntros "He". wp_bind. done. Qed.

  Lemma wp_list_get_item_ref_loan env p iv i o w items :
    val_to_Z iv ssize_t = Some i -> contents model ListPayload w o = Some items ->
    fntbl_entry (idx_get_ref env) (list_ref_body env) -∗ array_checks env -∗
    valid_index_at (idx_valid env) i -∗ retain_item (idx_retain env) -∗ loans ListPayload -∗
    receiver p o -∗ runtime w None -∗
    WP call_index (idx_get_ref env) p iv
      {{ v, receiver p o ∗ runtime w None ∗ retained w (at_index items i) v }}.
  Proof.
    iIntros (Hi Hitems) "Hfn #Hchecks #Hvalid #Hretain #Hheap Hp Hw".
    iApply (wp_index_frame _ _ _ _ i with "Hfn"); try done.
    iIntros (a b Ha Hb) "Ha Hb".
    iApply wps_goto; [by rewrite /index_blocks lookup_fmap /=|iNext].
    iApply (wps_bounds_check_loan _ _ _ _ _ ListPayload env a b "#1" "#2" "#3" p iv i o w items _ _
      Ha Hb Hi Hitems with "Hchecks Hvalid Hheap Hp Hw Ha Hb").
    iIntros "Hp Hw Ha Hb". destruct (at_index items i) as [x|] eqn:Hx.
    - iApply wps_goto; [by rewrite /index_blocks lookup_fmap /=|iNext].
      iApply wps_goto; [by rewrite /index_blocks lookup_fmap /=|iNext].
      rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply wp_cast_operand.
      iApply (wp_array_item_loan _ _ _ _ _ ListPayload a b p iv i o w items x _
        Ha Hb Hi Hitems Hx with "Hheap Hp Hw Ha Hb").
      iIntros (Hlive) "#Hbounds Hp Hw Ha Hb".
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iPoseProof ("Hretain" $! w x with "[] Hw") as "Hcall"; first done.
      iApply (wp_wand with "Hcall"). iIntros (v) "(-> & Href & Hw)".
      iApply wps_return.
      iDestruct (forget_index _ _ _ _ _ Ha Hb Hi with "Ha Hb") as "[Ha Hb]".
      iFrame "Ha Hb Hp Hw Hbounds Href". done.
    - iApply wps_goto; [by rewrite /index_blocks lookup_fmap /=|iNext].
      iApply wps_return.
      iDestruct (forget_index _ _ _ _ _ Ha Hb Hi with "Ha Hb") as "[Ha Hb]".
      iFrame "Ha Hb Hp Hw". done.
  Qed.

  Lemma wp_list_get_item_ref env p iv i o w items :
    val_to_Z iv ssize_t = Some i -> contents model ListPayload w o = Some items ->
    fntbl_entry (idx_get_ref env) (list_ref_body env) -∗ array_checks env -∗
    valid_index_at (idx_valid env) i -∗ retain_item (idx_retain env) -∗ heap ListPayload -∗
    receiver p o -∗ runtime w None -∗
    WP call_index (idx_get_ref env) p iv
      {{ v, receiver p o ∗ runtime w None ∗ retained w (at_index items i) v }}.
  Proof.
    iIntros (Hi Hitems) "Hfn Hchecks Hvalid Hretain Hheap".
    iApply (wp_list_get_item_ref_loan env p iv i o w items Hi Hitems
      with "Hfn Hchecks Hvalid Hretain [Hheap]").
    by iApply (array_heap_loans with "Hheap").
  Qed.

  Local Lemma wp_test_null (Φ : val -> iProp Σ) :
    Φ (i2v 1 i32) -∗
    WP BinOp (EqOp i32) PtrOp PtrOp (Val NULL_loc) (Val NULL_loc) {{ Φ }}.
  Proof.
    iIntros "HΦ". iApply (wp_binop_det_pure (i2v 1 i32)); last by iNext.
    intros σ result. split.
    - inversion 1; simplify_eq => //.
      revert select (val_to_loc _ = _).
      rewrite val_to_of_loc. intros [= <-].
      revert select (heap_loc_eq _ _ _ = _). rewrite heap_loc_eq_NULL_NULL.
      intros [= <-]. revert select (val_of_Z _ _ _ = _).
      rewrite val_of_Z_bool. by intros [= <-].
    - intros ->. eapply CmpOpPP;
        [apply val_to_of_loc|apply val_to_of_loc|apply heap_loc_eq_NULL_NULL|done|done].
  Qed.

  Definition strong_blocks env (a b m : loc) :=
    subst_stmt [("op", val_of_loc a); ("i", val_of_loc b); ("item", val_of_loc m)]
      <$> f_code (strong_body env).

  Definition strong_post a b m (Φ : val -> iProp Σ) v : iProp Σ :=
    (a ↦|void*| ∗ b ↦|it_layout ssize_t| ∗ m ↦|void*| ∗ Φ v)%I.

  Lemma wp_strong_frame env api p iv i Φ :
    val_to_Z iv ssize_t = Some i ->
    fntbl_entry api (strong_body env) -∗
    (∀ a b m, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b (it_layout ssize_t)⌝ -∗
      a ↦ val_of_loc p -∗ b ↦ iv -∗ m ↦|void*| -∗
      WPs Goto "#0" {{ strong_blocks env a b m, strong_post a b m Φ }}) -∗
    WP call_index api p iv {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; iv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|m [|? ?]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "[Hm _]".
      iExists (strong_post a b m Φ). iSplitL.
      + by iApply ("Hbody" with "[] [] Ha Hb Hm").
      + iIntros (v) "(Ha & Hb & Hm & HΦ)". by iFrame.
  Qed.

  Definition check_item (m : loc) :=
    IfS (IntOp i32) (Some "#2")
      (BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val m))%E (Val NULL_loc))
      (Goto "#3") (Goto "#4").

  Local Lemma wps_strong_result env a b m p items o w i v :
    (⌜at_index items i = None⌝ -∗ index_globals runtime ListPayload env ∗
      index_setter model runtime ListPayload env) -∗
    receiver p o -∗ runtime w None -∗ retained w (at_index items i) v -∗
    a ↦|void*| -∗ b ↦|it_layout ssize_t| -∗ m ↦|void*| -∗
    WPs (Val m <-{PtrOp} Val v; check_item m)
      {{ strong_blocks env a b m, strong_post a b m (post ListStrong p items o w i) }}.
  Proof.
    iIntros "Hmiss Hp Hw Hitem Ha Hb Hm".
    destruct (at_index items i) as [x|] eqn:Hx.
    - iDestruct "Hitem" as "(-> & %Hlive & #Hbounds & Href)".
      iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
      iIntros (Hm) "Hm". rewrite /check_item. wps_bind. wp_bind.
      iPoseProof (read_local m (address w x) Hm) as "#Hread".
      iApply ("Hread" with "Hm"). iIntros "Hm".
      iApply (wp_test_nonnull with "Hbounds"). iApply (wps_if _ _ _ _ _ _ _ 0%Z); first done.
      iApply wps_goto; [by rewrite /strong_blocks lookup_fmap /=|iNext].
      iApply wps_goto; [by rewrite /strong_blocks lookup_fmap /=|iNext].
      rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply ("Hread" with "Hm"). iIntros "Hm". iApply wps_return.
      iFrame "Ha Hb". iSplitL "Hm"; first by iApply (forget_pointer with "Hm").
      by iApply (read_hit _ _ _ _ _ _ ListStrong _ _ _ _ _ _ Hx Hlive with "Hp Hw Href").
    - iDestruct "Hitem" as %->.
      iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
      iIntros (Hm) "Hm". rewrite /check_item. wps_bind. wp_bind.
      iPoseProof (read_local m NULL_loc Hm) as "#Hread".
      iApply ("Hread" with "Hm"). iIntros "Hm".
      iApply wp_test_null. iApply (wps_if _ _ _ _ _ _ _ 1%Z); first done.
      iApply wps_goto; [by rewrite /strong_blocks lookup_fmap /=|iNext].
      iDestruct ("Hmiss" with "[]") as "[Hglobals Hsetter]"; first done.
      iApply (wps_index_error model runtime ListPayload env w _ _ with "Hglobals Hsetter Hw").
      iIntros "Herr". iFrame "Ha Hb".
      iSplitL "Hm"; first by iApply (forget_pointer with "Hm").
      by iApply (read_miss _ _ _ _ _ _ ListStrong _ _ _ _ _ Hx with "Hp Herr").
  Qed.

  Definition strong_dependencies env : iProp Σ :=
    (deps ListPayload env ∗ fntbl_entry (idx_get_ref env) (list_ref_body env) ∗
      retain_item (idx_retain env))%I.

  Lemma wp_strong_at_loan_guarded env api p iv items o w i :
    val_to_Z iv ssize_t = Some i -> contents model ListPayload w o = Some items ->
    fntbl_entry api (strong_body env) -∗ array_checks env -∗ loans ListPayload -∗
    (⌜at_index items i = None⌝ -∗ index_globals runtime ListPayload env ∗
      index_setter model runtime ListPayload env) -∗
    fntbl_entry (idx_get_ref env) (list_ref_body env) -∗ retain_item (idx_retain env) -∗
    valid_index_at (idx_valid env) i -∗ receiver p o -∗ runtime w None -∗
    WP call_index api p iv {{ post ListStrong p items o w i }}.
  Proof.
    iIntros (Hi Hitems) "Hfn #Hchecks #Hheap Hmiss #Href #Hretain
      #Hvalid Hp Hw".
    iApply (wp_strong_frame _ _ _ _ i with "Hfn"); first done.
    iIntros (a b m Ha Hb) "Ha Hb Hm".
    iApply wps_goto; [by rewrite /strong_blocks lookup_fmap /=|iNext].
    iApply (wps_array_check_loan _ _ _ _ _ ListPayload env a p o w items _ _ Ha Hitems
      with "Hchecks Hheap Hp Hw Ha"). iIntros "Hp Hw Ha".
    iApply wps_goto; [by rewrite /strong_blocks lookup_fmap /=|iNext].
    iApply wps_goto; [by rewrite /strong_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iPoseProof (wp_list_get_item_ref_loan env p iv i o w items Hi Hitems
      with "Href Hchecks Hvalid Hretain Hheap Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & Hw & Hitem)".
    iDestruct (forget_index _ _ _ _ _ Ha Hb Hi with "Ha Hb") as "[Ha Hb]".
    by iApply (wps_strong_result env a b m p items o w i v
      with "Hmiss Hp Hw Hitem Ha Hb Hm").
  Qed.

  Lemma wp_strong_at_loan env api p iv items o w i :
    val_to_Z iv ssize_t = Some i -> contents model ListPayload w o = Some items ->
    fntbl_entry api (strong_body env) -∗ array_checks env -∗ loans ListPayload -∗
    index_globals runtime ListPayload env -∗ index_setter model runtime ListPayload env -∗
    fntbl_entry (idx_get_ref env) (list_ref_body env) -∗ retain_item (idx_retain env) -∗
    valid_index_at (idx_valid env) i -∗ receiver p o -∗ runtime w None -∗
    WP call_index api p iv {{ post ListStrong p items o w i }}.
  Proof.
    iIntros (Hi Hitems) "Hfn Hchecks Hheap Hglobals Hsetter".
    iApply (wp_strong_at_loan_guarded env api p iv items o w i Hi Hitems
      with "Hfn Hchecks Hheap [Hglobals Hsetter]").
    iIntros "_". by iFrame.
  Qed.

  Lemma wp_strong_at env api p iv items o w i :
    val_to_Z iv ssize_t = Some i -> contents model ListPayload w o = Some items ->
    fntbl_entry api (strong_body env) -∗ strong_dependencies env -∗
    valid_index_at (idx_valid env) i -∗ receiver p o -∗ runtime w None -∗
    WP call_index api p iv {{ post ListStrong p items o w i }}.
  Proof.
    iIntros (Hi Hitems) "Hfn ((Hchecks & Hheap & Hglobals & Hsetter) & Href & Hretain)".
    iApply (wp_strong_at_loan env api p iv items o w i Hi Hitems
      with "Hfn Hchecks [Hheap] Hglobals Hsetter Href Hretain").
    by iApply (array_heap_loans with "Hheap").
  Qed.

  Lemma wp_PyList_GetItemRef env api :
    fntbl_entry api (strong_body env) -∗ strong_dependencies env -∗
    (□ ∀ i, valid_index_at (idx_valid env) i) -∗
    array_read_spec model runtime receiver owned_ref live address ListStrong api.
  Proof.
    iIntros "#Hfn #Hdeps #Hvalid !>" (p iv items o w i Hi Hitems) "Hp Hw".
    iApply (wp_strong_at env api p iv items o w i Hi Hitems with "Hfn Hdeps [] Hp Hw").
    by iApply "Hvalid".
  Qed.

  Lemma wp_PyList_GetItemRef_nonnegative env api p iv items o w i :
    val_to_Z iv ssize_t = Some i -> (0 <= i)%Z ->
    contents model ListPayload w o = Some items ->
    fntbl_entry api (strong_body env) -∗ strong_dependencies env -∗
    fntbl_entry (idx_valid env) impl_valid_index -∗ receiver p o -∗ runtime w None -∗
    WP call_index api p iv {{ post ListStrong p items o w i }}.
  Proof.
    iIntros (Hi Hnonnegative Hitems) "Hfn Hdeps Hvalid Hp Hw".
    iApply (wp_strong_at env api p iv items o w i Hi Hitems with "Hfn Hdeps [Hvalid] Hp Hw").
    by iApply (wp_valid_index_nonnegative with "Hvalid").
  Qed.
End ListRetain.
