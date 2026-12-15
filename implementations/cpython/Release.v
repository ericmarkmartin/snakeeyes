From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import ReferenceWrappers Immortal Decrement ReleaseCode.

Local Open Scope Z_scope.

Section Release.
  Context `{!refinedcG Σ}.

  Definition can_release dealloc p Q : iProp Σ :=
    (∃ n q, ⌜0 < n <= max_int u32 /\ (immortal n = false -> q = 1%Qp)⌝ ∗
      full_count p n q ∗ release_next dealloc p n q Q)%I.

  Lemma release_nonnull dec dealloc check p Q :
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗ can_release dealloc p Q -∗
    WP call_ptr dec p {{ _, Q }}.
  Proof.
    iIntros "Hfn Hcheck Hrelease". iDestruct "Hrelease" as (n q [Hn Hq]) "[Hcount Hnext]".
    by iApply (wp_decrement_bit _ _ _ _ _ _ _ Hn Hq with "Hfn Hcheck Hcount Hnext").
  Qed.

  Lemma wp__Py_DecRef api dec dealloc check p Q :
    fntbl_entry api (impl__Py_DecRef dec) -∗ fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗ can_release dealloc p Q -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hapi Hdec Hcheck Hrelease".
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc p) with "Hapi").
    by iApply (release_nonnull with "Hdec Hcheck Hrelease").
  Qed.

  (* When the count is shared and mortal, the signed helper runs the
     original narrowing cast. No deallocator contract is needed. *)
  Lemma wp_shared_decref api xdec dec dealloc check p n :
    1 < n <= max_int i32 -> p <> NULL_loc ->
    fntbl_entry api (impl_Py_DecRef xdec) -∗ fntbl_entry xdec (impl_Py_XDECREF dec) -∗
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl__Py_IsImmortal -∗ full_count p n 1 -∗
    WP call_ptr api p {{ _, full_count p (n - 1) 1 }}.
  Proof.
    iIntros (Hn Hne) "Hapi Hxdec Hdec Htest Hcount".
    iAssert (loc_in_bounds p 0) as "#Hbounds".
    { iDestruct "Hcount" as "[#Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc p) with "Hapi").
    iApply (wp_nullable_reference _ _ _ _ _ (val_to_of_loc p) with "Hxdec []").
    { by iApply wp_if_precond_alloc. }
    rewrite decide_False; last done.
    iApply (wp_decrement_mortal with "Hdec Htest Hcount"); first lia.
    change (1 < n <= 2147483647) in Hn.
    rewrite /release_next /immortal bool_decide_false; last by change (~ (2147483648 <= n)); lia.
    rewrite decide_False; last lia. by iIntros "$".
  Qed.

  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned_ref : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition release_counts dealloc : iProp Σ :=
    (□ ∀ p o w err, ⌜p.2 <> 0⌝ -∗ owned_ref p o -∗ runtime w err -∗
      can_release dealloc p (∃ after, ⌜release o err w after⌝ ∗ runtime after err))%I.

  Lemma wp_Py_XDECREF xdec dec dealloc check :
    fntbl_entry xdec (impl_Py_XDECREF dec) -∗
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗ release_counts dealloc -∗
    decref_spec runtime owned_ref release xdec.
  Proof.
    iIntros "#Hxdec #Hdec #Htest #Hcounts !>" (v obj w err) "Href Hw".
    destruct obj as [o|].
    - iDestruct "Href" as (p [Hv Hnz]) "Href".
      destruct (val_of_to_loc _ _ Hv) as [->|[-> ->]]; last done.
      iPoseProof ("Hcounts" $! p o w err with "[] Href Hw") as "Hrelease"; first done.
      iAssert (loc_in_bounds p 0) as "#Hbounds".
      { iDestruct "Hrelease" as (n q _) "[[#Hb _] _]".
        iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iApply (wp_nullable_reference _ _ _ _ _ Hv with "Hxdec []").
      { by iApply wp_if_precond_alloc. }
      rewrite decide_False; last by intros ->.
      by iApply (release_nonnull with "Hdec Htest Hrelease").
    - iDestruct "Href" as %Hv.
      iApply (wp_nullable_reference _ _ _ _ _ Hv with "Hxdec []"); first iApply wp_if_precond_null.
      rewrite decide_True; last done. iExists w. by iFrame.
  Qed.

  Lemma wp_Py_DecRef api xdec dec dealloc check :
    fntbl_entry api (impl_Py_DecRef xdec) -∗ fntbl_entry xdec (impl_Py_XDECREF dec) -∗
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗ release_counts dealloc -∗
    decref_spec runtime owned_ref release api.
  Proof.
    iIntros "#Hapi #Hxdec #Hdec #Htest #Hcounts !>" (v obj w err) "Href Hw".
    iAssert (⌜is_Some (val_to_loc v)⌝)%I as %[p Hv].
    { destruct obj as [o|].
      - iDestruct "Href" as (p [Hv _]) "_". by iPureIntro; exists p.
      - iDestruct "Href" as %Hv. by iPureIntro; exists NULL_loc. }
    iApply (wp_reference_void _ _ _ _ _ Hv with "Hapi").
    iPoseProof (wp_Py_XDECREF with "Hxdec Hdec Htest Hcounts") as "#Hcall".
    by iApply ("Hcall" with "Href Hw").
  Qed.
End Release.
