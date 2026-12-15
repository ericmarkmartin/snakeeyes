From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed.
From SnakeEyes.CAPI Require Import Unary Ternary Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck IndexBounds IndexError
  IndexRead ListResizeFrame ListSlots ListSetFrame ListSetBounds ListSetWrite ListSetError.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section SetItem.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wps_drop_local xdec a p (P : iProp Σ) Q Φ s :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗ WP call_ptr xdec p {{ _, P }} -∗
    (a ↦|void*| -∗ P -∗ WPs s {{ Q, Φ }}) -∗
    WPs (expr: Call (Val xdec) [@{expr} UnOp (CastOp $ PtrOp) PtrOp (use{PtrOp} (Val a))];
      s) {{ Q, Φ }}.
  Proof.
    iIntros (Ha) "Ha Hcall Hnext".
    iPoseProof (read_local _ p Ha) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (ignored) "HP".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    by iApply ("Hnext" with "Ha HP").
  Qed.

  (* The ownership handoff takes place at the physical call site. On a
     hit the new array is visible at entry to Py_XDECREF. On a miss the
     error setter runs in the state returned by dropping the new item. *)
  Definition setitem_continuation env msg xdec p t flags base xs n cap i q (Φ : val -> iProp Σ) :=
    match at_index xs i with
    | Some old => (object_type p t -∗ type_flags t flags -∗
        list_header p base n cap -∗ list_slots token base (replace_at xs i q) cap -∗
        WP call_ptr xdec old {{ _, Φ (i2v 0 i32) }})%I
    | None => (object_type p t -∗ type_flags t flags -∗
        list_header p base n cap -∗ list_slots token base xs cap -∗
        WP call_ptr xdec q {{ _, WP setitem_error env msg {{ _, Φ (i2v (-1) i32) }} }})%I
    end.

  Theorem wp_PyList_SetItem_at env msg xdec api p t flags base xs n cap iv i q Φ :
    feature flags (1 ≪ 25) = true -> val_to_Z iv i64 = Some i -> n = Z.of_nat (length xs) ->
    fntbl_entry api (setitem_body env msg xdec) -∗ array_checks env -∗
    valid_index_at (idx_valid env) i -∗ object_type p t -∗ type_flags t flags -∗
    list_header p base n cap -∗ list_slots token base xs cap -∗
    setitem_continuation env msg xdec p t flags base xs n cap i q Φ -∗
    WP call_three api p iv q {{ Φ }}.
  Proof.
    iIntros (Hflag Hiv ->) "#Hfn #Hchecks #Hguard Hp Hflags (Hn & Hcap & Hitems) Hslots Hnext".
    iApply (wp_setitem_frame _ _ _ _ _ _ _ _ _ Hiv with "Hfn").
    iIntros (f Ha Hb Hc) "Ha Hb Hc Hs Hm Hr".
    iApply (wps_setitem_check _ _ _ _ _ _ _ (length xs) _ _ _ Ha Hb Hflag Hiv ltac:(lia)
      with "Hchecks Hguard Hp Hflags Hn Ha Hb Hs").
    iIntros (Hs) "Hp Hflags Hn Ha Hb Hs".
    rewrite /setitem_continuation.
    have Hbounds := at_index_none xs i.
    destruct (at_index xs i) as [old|] eqn:Hindex.
    - have Hhit : in_range i (length xs) = true by destruct (in_range i (length xs)); naive_solver.
      rewrite Hhit. setitem_jump.
      iApply (wps_setitem_exchange _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs Hb Hc Hiv Hindex
        with "Hs Hb Hc Hm Hitems Hslots").
      iIntros (Hm) "Hs Hb Hc Hm Hitems Hslots".
      iPoseProof ("Hnext" with "Hp Hflags [$Hn $Hcap $Hitems] Hslots") as "Hdrop".
      iApply (wps_drop_local _ _ _ _ _ _ _ Hm with "Hm Hdrop"). iIntros "Hm HΦ".
      by iApply (wps_setitem_return _ _ _ _ _ 0 with "Ha Hb Hc Hs Hm Hr HΦ").
    - rewrite (proj1 Hbounds eq_refl). setitem_jump.
      iPoseProof ("Hnext" with "Hp Hflags [$Hn $Hcap $Hitems] Hslots") as "Hdrop".
      iApply (wps_drop_local _ _ _ _ _ _ _ Hc with "Hc Hdrop"). iIntros "Hc Herror".
      wps_bind. iApply (wp_wand with "Herror"). iIntros (ignored) "HΦ".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
      iPoseProof (forget_int _ _ _ _ Hb Hiv with "Hb") as "Hb".
      by iApply (wps_setitem_return _ _ _ _ _ (-1) with "Ha Hb Hc Hs Hm Hr HΦ").
  Qed.
End SetItem.
