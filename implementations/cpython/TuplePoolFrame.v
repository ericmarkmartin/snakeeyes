From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Ssize.
From SnakeEyes.CPython Require Import Fields GCLinkFields ReserveCells ListNewCode ListFreelist
  TupleArrayFrame TuplePoolCode TuplePoolFields.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record tuple_cache := TupleCache {
  tc_new : loc;
  tc_lists : loc;
  tc_get : loc;
  tc_tls : loc
}.

Definition cache_body c := impl_maybe_freelist_pop (tc_new c) (tc_lists c).

Record cache_frame := CacheFrame { tf_n : loc; tf_lists : loc; tf_index : loc; tf_op : loc }.

Definition cache_blocks c f :=
  subst_stmt [("size", val_of_loc (tf_n f)); ("freelists", val_of_loc (tf_lists f));
              ("index", val_of_loc (tf_index f)); ("op", val_of_loc (tf_op f))] <$>
    f_code (cache_body c).

Ltac cache_jump :=
  iApply wps_goto;
    [rewrite /cache_blocks lookup_fmap /cache_body; cbn [impl_maybe_freelist_pop f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Cache.
  Context `{!refinedcG Σ}.

  Definition cache_entries c api :=
    (fntbl_entry api (cache_body c) ∗
     fntbl_entry (tc_lists c) (impl__Py_object_freelists_GET (tc_get c)) ∗
     fntbl_entry (tc_get c) (impl__PyThreadState_GET (tc_tls c)))%I.

  Definition cache_post f (Φ : val -> iProp Σ) v :=
    (tf_n f ↦|it_layout i64| ∗ tf_lists f ↦|void*| ∗ tf_index f ↦|it_layout i64| ∗
     tf_op f ↦|void*| ∗ Φ v)%I.

  (* A cached tuple is detached. Its first slot holds the next link, and
     _Py_NewReference must give the popped object a fresh reference. *)
  Definition tuple_pop c interp j p (Φ : val -> iProp Σ) :=
    (∃ next k, ⌜1 ≤ k⌝ ∗ loc_in_bounds p (ly_size struct_tupleobject) ∗
      pointer_word (tuple_start p) next ∗ signed_cell (tuple_count interp j) k ∗
      (pointer_word (tuple_head interp j) next -∗
       signed_cell (tuple_count interp j) (k-1) -∗ pointer_word (tuple_start p) next -∗
       WP call_ptr (tc_new c) p {{ _, Φ (val_of_loc p) }}))%I.

  Definition tuple_bucket c interp j (Φ : val -> iProp Σ) :=
    (∃ p, pointer_word (tuple_head interp j) p ∗ wp_if_precond p ∗
     if decide (p = NULL_loc)
       then (pointer_word (tuple_head interp j) p -∗ Φ (val_of_loc NULL_loc))
       else tuple_pop c interp j p Φ)%I.

  Definition cache_request c t interp n (Φ : val -> iProp Σ) :=
    (freelist_context (tc_tls c) t interp ∗
      (freelist_context (tc_tls c) t interp -∗
       if decide (1 ≤ n ≤ 20) then tuple_bucket c interp (n-1) Φ else Φ (val_of_loc NULL_loc)))%I.

  Lemma wp_cache_frame e api iv n Φ :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (cache_body e) -∗
    (∀ f, ⌜has_layout_loc (tf_n f) (it_layout i64)⌝ -∗
      tf_n f ↦ iv -∗ tf_lists f ↦|void*| -∗ tf_index f ↦|it_layout i64| -∗ tf_op f ↦|void*| -∗
      WPs Goto "#0" {{ cache_blocks e f, cache_post f Φ }}) -∗
    WP Call (Val api) [Val iv] {{ Φ }}.
  Proof.
    iIntros (Hiv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [iv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [exact (val_to_Z_length _ _ _ Hiv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|c [|d [|? ?]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hb & Hc & Hd & _)".
      set f := CacheFrame a b c d. iExists (cache_post f Φ). iSplitL.
      + by iApply ("Hbody" $! f with "[] Ha Hb Hc Hd").
      + iIntros (v) "(Ha & Hb & Hc & Hd & HΦ)". by iFrame.
  Qed.

End Cache.
