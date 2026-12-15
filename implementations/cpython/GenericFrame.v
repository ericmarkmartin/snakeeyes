From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Iris Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Stack Branch Memory.
From SnakeEyes.CPython Require Import ReferenceWrappers GenericCode.

Local Open Scope string_scope.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition indexed_blocks fn first second tmp (a b c : loc) :=
    subst_stmt [(first, val_of_loc a); (second, val_of_loc b); (tmp, val_of_loc c)] <$> f_code fn.
  Definition indexed_post it ly a b c (Φ : val -> iProp Σ) v :=
    (a ↦|void*| ∗ b ↦|it_layout it| ∗ c ↦|ly| ∗ Φ v)%I.

  Lemma wp_index_local first second tmp it ly fn api p i n Φ :
    f_args fn = [(first, void*); (second, it_layout it)] ->
    f_local_vars fn = [(tmp, ly)] -> f_init fn = "#0" ->
    val_to_Z i it = Some n ->
    fntbl_entry api fn -∗
    (∀ a b c, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b (it_layout it)⌝ -∗
      a ↦ val_of_loc p -∗ b ↦ i -∗ c ↦|ly| -∗
      WPs Goto "#0" {{ indexed_blocks fn first second tmp a b c, indexed_post it ly a b c Φ }}) -∗
    WP call_index api p i {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit Hi) "Hfn Hnext".
    iApply (wp_call (val_of_loc api) [val_of_loc p; i] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|c [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "[Hc _]".
      iExists (indexed_post it ly a b c Φ). iSplitL.
      + by iApply ("Hnext" with "[] [] Ha Hb Hc").
      + iIntros (v) "(Ha & Hb & Hc & Hv)". by iFrame.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition object_allocation n (r : val) : iProp Σ :=
    (∃ p, ⌜val_to_loc r = Some p⌝ ∗
      alloc_post NULL_loc zero_byte (max_int ssize_t) (owned_block token)
        ObjectDomain (Uninitialized n) p)%I.

  Lemma wp__PyObject_MallocWithType api malloc t v n :
    val_to_Z v u64 = Some n ->
    fntbl_entry api (impl__PyObject_MallocWithType malloc) -∗
    malloc_api token ObjectDomain malloc -∗
    WP call_index api t v {{ object_allocation n }}.
  Proof.
    iIntros (Hv) "Hapi #Hmalloc".
    iApply (wp_index_local "tp" "size" "mem" u64 void* with "Hapi"); [done|done|done|exact Hv|].
    iIntros (a b c Ha Hb) "Ha Hb Hc". iApply wps_goto; first by rewrite /indexed_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iPoseProof ("Hmalloc" $! v n with "[//]") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hr".
    iDestruct "Hr" as (p Hr) "Hblock".
    iApply (wps_store _ _ _ PtrOp with "Hc"); first exact (val_to_loc_length _ (ex_intro _ _ Hr)).
    iIntros (Hc) "Hc". wps_bind.
    iApply (wp_reference_load _ _ _ _ Hc Hr with "Hc"). iIntros "Hc".
    iApply wps_return. rewrite /indexed_post.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
    iPoseProof (forget_reference _ _ _ Hc Hr with "Hc") as "Hc".
    iFrame "Ha Hb Hc". iExists p. by iFrame.
  Qed.
End Frame.
