From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Ssize Branch.
From SnakeEyes.CPython Require Import Fields Probe TruthDispatch TypeChecks SetSize
  Payload GCHeader InitVar ObjectDropType SizeWord GCLinkFields ReserveCells ListNewCode
  ListFreelist TupleArrayFrame TuplePoolFields TupleFreeCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record tuple_push := TuplePush {
  push_base : loc;
  push_type : loc;
  push_exact : loc;
  push_size : loc;
  push_lists : loc;
  push_get : loc;
  push_tls : loc
}.

Definition push_body e :=
  impl_maybe_freelist_push (push_base e) (push_exact e) (push_size e) (push_lists e).

Record push_frame := PushFrame { pf_op : loc; pf_lists : loc; pf_index : loc }.

Definition push_blocks e f :=
  subst_stmt [("op", val_of_loc (pf_op f)); ("freelists", val_of_loc (pf_lists f));
    ("index", val_of_loc (pf_index f))] <$> f_code (push_body e).

Ltac push_jump :=
  iApply wps_goto;
    [rewrite /push_blocks lookup_fmap /push_body; cbn [impl_maybe_freelist_push f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Push.
  Context `{!refinedcG Σ}.

  Definition push_entries e api : iProp Σ :=
    (fntbl_entry api (push_body e) ∗
     fntbl_entry (push_type e) impl_Py_TYPE ∗
     fntbl_entry (push_exact e) (impl_Py_IS_TYPE (push_type e)) ∗
     fntbl_entry (push_size e) impl_Py_SIZE ∗
     fntbl_entry (push_lists e) (impl__Py_object_freelists_GET (push_get e)) ∗
     fntbl_entry (push_get e) (impl__PyThreadState_GET (push_tls e)))%I.

  Definition push_post f (Φ : val -> iProp Σ) v :=
    (pf_op f ↦|void*| ∗ pf_lists f ↦|void*| ∗ pf_index f ↦|it_layout i64| ∗ Φ v)%I.

  Lemma wp_push_frame e api p Φ :
    fntbl_entry api (push_body e) -∗
    (∀ f, ⌜has_layout_loc (pf_op f) void*⌝ -∗
      pf_op f ↦ val_of_loc p -∗ pf_lists f ↦|void*| -∗ pf_index f ↦|it_layout i64| -∗
      WPs Goto "#0" {{ push_blocks e f, push_post f Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|c [|? ?]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hb & Hc & _)".
      set f := PushFrame a b c. iExists (push_post f Φ). iSplitL.
      + by iApply ("Hbody" $! f with "[] Ha Hb Hc").
      + iIntros (v) "(Ha & Hb & Hc & HΦ)". by iFrame.
  Qed.

  Lemma read_tuple_size a p api n :
    has_layout_loc a void* ->
    fntbl_entry api impl_Py_SIZE -∗
    reads_size (a ↦ val_of_loc p ∗ size_word p n) (size_call_expr api a) n.
  Proof.
    iIntros (Ha) "Hfn". iApply (read_size_call _ _ _ _ _ Ha).
    by iApply (wp_Py_SIZE_word with "Hfn").
  Qed.

  Lemma read_tuple_exact e a p t R :
    has_layout_loc a void* ->
    valid_pointer R t -∗ valid_pointer R (push_base e) -∗
    fntbl_entry (push_type e) impl_Py_TYPE -∗
    fntbl_entry (push_exact e) (impl_Py_IS_TYPE (push_type e)) -∗
    reads_flag (a ↦ val_of_loc p ∗ type_word p t ∗ R)
      (type_test (push_exact e) (push_base e) (object_arg a)) (same_type t (push_base e)).
  Proof.
    iIntros (Ha) "Ht Hbase Hget His". iApply flag_type_test.
    - by iApply read_cast; iApply read_local.
    - iApply (read_Py_IS_TYPE_from with "Ht Hbase [Hget] His").
      by iApply (wp_Py_TYPE_word with "Hget").
  Qed.
End Push.
