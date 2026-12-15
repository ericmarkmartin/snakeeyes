From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.CAPI Require Import Indexed Reference.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch SequenceCheck FeatureSizes IndexedCode
  IndexBounds IndexFields IndexLoans IndexError.

Local Open Scope string_scope.

Definition index_blocks fn (a b : loc) :=
  subst_stmt [("op", val_of_loc a); ("i", val_of_loc b)] <$> f_code fn.

Definition check_array kind env a :=
  IfS (IntOp i32) (Some "#1")
    (lacks_feature (idx_feature env) (idx_type env) (index_bit kind) a)
    (Goto "#5") (Goto "#6").

Definition check_bounds kind env a b join miss hit :=
  IfS (IntOp i32) (Some join)
    (out_of_bounds kind (idx_valid env) (idx_size env) a b)
    (Goto miss) (Goto hit).

Section Read.
  Context `{!refinedcG Σ}.

  Definition index_post a b (Φ : val -> iProp Σ) v : iProp Σ :=
    (a ↦|void*| ∗ b ↦|it_layout ssize_t| ∗ Φ v)%I.

  Lemma wp_index_frame fn api p iv i Φ :
    f_args fn = [("op", void*); ("i", it_layout ssize_t)] ->
    f_local_vars fn = [] -> f_init fn = "#0" ->
    val_to_Z iv ssize_t = Some i ->
    fntbl_entry api fn -∗
    (∀ a b, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b (it_layout ssize_t)⌝ -∗
      a ↦ val_of_loc p -∗ b ↦ iv -∗
      WPs Goto "#0" {{ index_blocks fn a b, index_post a b Φ }}) -∗
    WP call_index api p iv {{ Φ }}.
  Proof.
    iIntros (Ha Hb Hinit Hi) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; iv] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Ha. constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
    - rewrite Ha Hb Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Harg Htail]; subst.
      inversion Htail as [|b ? rest ? Hindex Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (index_post a b Φ). iSplitL.
      + by iApply ("Hbody" with "[] [] Ha Hb").
      + iIntros (v) "(Ha & Hb & HΦ)". by iFrame.
  Qed.

  Lemma forget_index a b p iv i :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some i ->
    a ↦ val_of_loc p -∗ b ↦ iv -∗ a ↦|void*| ∗ b ↦|it_layout ssize_t|.
  Proof.
    iIntros (Ha Hb Hi) "Ha Hb". iSplitL "Ha".
    - by iApply (forget_pointer with "Ha").
    - by iApply (forget_int _ _ _ _ Hb Hi with "Hb").
  Qed.

  Context {W O E : Type}.
  Variable model : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Local Notation heap := (array_heap model runtime receiver live address).

  Local Notation loans := (array_loans model runtime receiver live address).

  Definition array_checks env : iProp Σ :=
    (fntbl_entry (idx_type env) impl_Py_TYPE ∗
      fntbl_entry (idx_feature env) impl_PyType_HasFeature ∗
      fntbl_entry (idx_size env) impl_Py_SIZE)%I.

  Lemma wps_array_check_loan kind env a p o w items blocks Φ :
    has_layout_loc a void* -> contents model kind w o = Some items ->
    array_checks env -∗ loans kind -∗ receiver p o -∗ runtime w None -∗ a ↦ val_of_loc p -∗
    (receiver p o -∗ runtime w None -∗ a ↦ val_of_loc p -∗
      WPs Goto "#6" {{ blocks, Φ }}) -∗
    WPs check_array kind env a {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hitems) "(#Htype & #Hfeature & _) #Hheap Hp Hw Ha Hnext".
    iDestruct ("Hheap" $! p o w items 0%Z with "[] Hp Hw") as "[Hloan _]"; first done.
    iDestruct "Hloan" as (t flags Hflag) "(Htypeptr & Hflags & Hclose)".
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iPoseProof (read_feature_bit _ _ _ t flags (index_bit kind)
      ltac:(by destruct kind) ltac:(by destruct kind) ltac:(by destruct kind)
      with "Hfeature Hget") as "#Hread".
    rewrite /check_array. wps_bind.
    iPoseProof (flag_negate with "Hread") as "#Hneg".
    iApply ("Hneg" with "[$Ha $Htypeptr $Hflags]"). iIntros (v Hv) "((Ha & Htypeptr) & Hflags)".
    iDestruct ("Hclose" with "Htypeptr Hflags") as "[Hp Hw]".
    rewrite Hflag in Hv. iApply wps_if; first exact Hv. by iApply ("Hnext" with "Hp Hw Ha").
  Qed.

  Lemma wps_bounds_check_loan kind env a b join miss hit p iv i o w items blocks Φ :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some i -> contents model kind w o = Some items ->
    array_checks env -∗ index_guard kind (idx_valid env) i -∗ loans kind -∗
    receiver p o -∗ runtime w None -∗ a ↦ val_of_loc p -∗ b ↦ iv -∗
    (receiver p o -∗ runtime w None -∗ a ↦ val_of_loc p -∗ b ↦ iv -∗
      WPs Goto (if at_index items i is Some _ then hit else miss) {{ blocks, Φ }}) -∗
    WPs check_bounds kind env a b join miss hit {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hb Hi Hitems) "(_ & _ & #Hsize) Hvalid #Hheap Hp Hw Ha Hb Hnext".
    iDestruct ("Hheap" $! p o w items i with "[] Hp Hw") as "[_ [Hloan _]]"; first done.
    iDestruct "Hloan" as (size) "(Hlen & Hread_size & Hclose)".
    iPoseProof ("Hread_size" with "Hsize") as "#Hread_size".
    iPoseProof (read_bounds_with size kind _ _ a b p iv i (Z.of_nat (length items))
      Ha Hb Hi (Nat2Z.is_nonneg _) with "Hread_size Hvalid") as "#Hread".
    rewrite /check_bounds. wps_bind.
    iApply ("Hread" with "[$Hb $Ha $Hlen]"). iIntros (v Hv) "(Hb & Ha & Hlen)".
    iDestruct ("Hclose" with "Hlen") as "[Hp Hw]".
    iApply wps_if; first exact Hv.
    have Hnone := at_index_none items i.
    destruct (at_index items i), (in_range i (Z.of_nat (length items)));
      try by iApply ("Hnext" with "Hp Hw Ha Hb").
    all: naive_solver.
  Qed.

  Lemma wp_array_item_loan kind a b p iv i o w items x (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some i -> contents model kind w o = Some items ->
    at_index items i = Some x ->
    loans kind -∗ receiver p o -∗ runtime w None -∗ a ↦ val_of_loc p -∗ b ↦ iv -∗
    (⌜borrowed live address w (Some x) (val_of_loc (address w x))⌝ -∗
      loc_in_bounds (address w x) 0 -∗
      receiver p o -∗ runtime w None -∗ a ↦ val_of_loc p -∗ b ↦ iv -∗
      Φ (val_of_loc (address w x))) -∗
    WP item_expr kind a b {{ Φ }}.
  Proof.
    iIntros (Ha Hb Hi Hitems Hx) "#Hheap Hp Hw Ha Hb HΦ".
    iDestruct ("Hheap" $! p o w items i with "[] Hp Hw") as "[_ [_ Hloan]]"; first done.
    iDestruct ("Hloan" $! x with "[]") as "(%Hlive & #Hbounds & Hcell)"; first done.
    iDestruct "Hcell" as (cell) "(Hentry & Hread & Hclose)".
    iPoseProof ("Hread" $! a b iv with "[] [] []") as "#Hread"; try done.
    iApply ("Hread" with "[$Ha $Hb $Hentry]"). iIntros "(Ha & Hb & Hentry)".
    iDestruct ("Hclose" with "Hentry") as "[Hp Hw]".
    iApply ("HΦ" with "[] Hbounds Hp Hw Ha Hb").
    iPureIntro. rewrite /borrowed val_to_of_loc. naive_solver.
  Qed.

  (* Existing proofs using the read-only array projection. *)
  Lemma wps_array_check kind env a p o w items blocks Φ :
    has_layout_loc a void* -> contents model kind w o = Some items ->
    array_checks env -∗ heap kind -∗ receiver p o -∗ runtime w None -∗ a ↦ val_of_loc p -∗
    (receiver p o -∗ runtime w None -∗ a ↦ val_of_loc p -∗
      WPs Goto "#6" {{ blocks, Φ }}) -∗
    WPs check_array kind env a {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hitems) "Hchecks Hheap".
    iApply (wps_array_check_loan kind env a p o w items blocks Φ Ha Hitems
      with "Hchecks [Hheap]"). by iApply (array_heap_loans with "Hheap").
  Qed.

  Lemma wps_bounds_check kind env a b join miss hit p iv i o w items blocks Φ :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some i -> contents model kind w o = Some items ->
    array_checks env -∗ index_guard kind (idx_valid env) i -∗ heap kind -∗
    receiver p o -∗ runtime w None -∗ a ↦ val_of_loc p -∗ b ↦ iv -∗
    (receiver p o -∗ runtime w None -∗ a ↦ val_of_loc p -∗ b ↦ iv -∗
      WPs Goto (if at_index items i is Some _ then hit else miss) {{ blocks, Φ }}) -∗
    WPs check_bounds kind env a b join miss hit {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hb Hi Hitems) "Hchecks Hvalid Hheap".
    iApply (wps_bounds_check_loan kind env a b join miss hit p iv i o w items blocks Φ
      Ha Hb Hi Hitems with "Hchecks Hvalid [Hheap]"). by iApply (array_heap_loans with "Hheap").
  Qed.

  Lemma wp_array_item kind a b p iv i o w items x (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some i -> contents model kind w o = Some items ->
    at_index items i = Some x ->
    heap kind -∗ receiver p o -∗ runtime w None -∗ a ↦ val_of_loc p -∗ b ↦ iv -∗
    (⌜borrowed live address w (Some x) (val_of_loc (address w x))⌝ -∗
      loc_in_bounds (address w x) 0 -∗
      receiver p o -∗ runtime w None -∗ a ↦ val_of_loc p -∗ b ↦ iv -∗
      Φ (val_of_loc (address w x))) -∗
    WP item_expr kind a b {{ Φ }}.
  Proof.
    iIntros (Ha Hb Hi Hitems Hx) "Hheap".
    iApply (wp_array_item_loan kind a b p iv i o w items x Φ Ha Hb Hi Hitems Hx
      with "[Hheap]"). by iApply (array_heap_loans with "Hheap").
  Qed.
End Read.
