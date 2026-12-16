From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch Increment CountWord GCReference
  Immortal ReferenceWrappers ReleaseCode Decrement ObjectDropCode ObjectDropType ObjectDrop
  ObjectRelease ObjectBlank.

Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.

  Definition private_drop_entries api rt get :=
    (∃ xdec dec dealloc guard,
      fntbl_entry api (impl_Py_DecRef xdec) ∗ fntbl_entry xdec (impl_Py_XDECREF dec) ∗
      fntbl_entry dec (impl_Py_DECREF dealloc guard) ∗ fntbl_entry guard impl__Py_IsImmortal ∗
      fntbl_entry dealloc (impl__Py_Dealloc rt get) ∗ fntbl_entry get impl_Py_TYPE)%I.

  (* No public root or graph descriptor is required for a private
     object. Pass ownership of its zeroed count, type and tracer to
     the actual destructor. The signed immortality test is exact at 1. *)
  Lemma wp_drop_private api rt get p cls slot (Q : iProp Σ) :
    private_drop_entries api rt get -∗
    low_count p 1 -∗ upper_half p -∗ object_type p cls -∗
    destructor_slot cls slot -∗ tracer_disabled rt -∗
    (count_space p -∗ object_type p cls -∗ destructor_slot cls slot -∗ tracer_disabled rt -∗
      WP call_ptr slot p {{ _, Q }}) -∗ WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "(%xdec & %dec & %dealloc & %guard & Hapi & Hxdec & Hdec & Hguard & Hdealloc & Hget)
      Hlo Hhi Htype Hslot Htrace Hnext".
    iPoseProof (last_word with "Hlo Hhi") as "Hcount".
    iAssert (loc_in_bounds p 0) as "#Hb".
    { iDestruct "Hcount" as "[#Hbound _]". iApply (loc_in_bounds_shorten with "Hbound"). lia. }
    iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[id Hid].
    have Hnz : p ≠ NULL_loc by intros ->.
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc p) with "Hapi").
    iApply (wp_nullable_reference _ _ _ _ _ (val_to_of_loc p) with "Hxdec []").
    { by iApply wp_if_precond_alloc. }
    rewrite decide_False; last done.
    iApply (wp_decrement_mortal with "Hdec Hguard Hcount"); first done.
    rewrite /release_next /=. iIntros "Hzero".
    iPoseProof (close_count_space with "Hzero") as "Hspace".
    iApply (wp__Py_Dealloc_from _ _ _ _ _ _ None with "Hdealloc [Hget] Htype Hslot Htrace").
    - by iApply (wp_Py_TYPE with "Hget").
    - iIntros "Htype Hslot Htrace". by iApply ("Hnext" with "Hspace Htype Hslot Htrace").
  Qed.
End Drop.
