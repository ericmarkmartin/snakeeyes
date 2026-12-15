From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed.
From SnakeEyes.CAPI Require Import Unary Ternary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers SizeDispatch SequenceCheck IndexBounds IndexError
  IndexRead ListResizeFrame ListSlots ListSetFrame ListSetBounds ListSetWrite ListSetError.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section SetItem.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wps_drop_value (xdec : loc) a v p (P : iProp Σ) Q Φ s :
    has_layout_loc a void* -> val_to_loc v = Some p ->
    a ↦ v -∗ WP Call (Val xdec) [Val v] {{ _, P }} -∗
    (a ↦|void*| -∗ P -∗ WPs s {{ Q, Φ }}) -∗
    WPs (expr: Call (Val xdec) [@{expr} UnOp (CastOp $ PtrOp) PtrOp (use{PtrOp} (Val a))];
      s) {{ Q, Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha Hcall Hnext".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    wp_bind. iApply (wp_reference_load _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_cast_loc _ _ p); first done. iNext.
    iApply (wp_wand with "Hcall"). iIntros (ignored) "HP".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iPoseProof (forget_reference _ _ _ Ha Hv with "Ha") as "Ha".
    by iApply ("Hnext" with "Ha HP").
  Qed.

  Lemma wps_drop_local xdec a p (P : iProp Σ) Q Φ s :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗ WP call_ptr xdec p {{ _, P }} -∗
    (a ↦|void*| -∗ P -∗ WPs s {{ Q, Φ }}) -∗
    WPs (expr: Call (Val xdec) [@{expr} UnOp (CastOp $ PtrOp) PtrOp (use{PtrOp} (Val a))];
      s) {{ Q, Φ }}.
  Proof.
    intros Ha. by apply (wps_drop_value _ _ _ _ _ _ _ _ Ha (val_to_of_loc p)).
  Qed.

  (* The caller opens exactly one writable slot on a hit, or exposes
     no storage on a miss. Returning the updated slot before Py_XDECREF
     lets the release continuation observe the completed store. *)
  Definition setitem_step env msg (xdec : loc) p t flags base n cap i q (Φ : val -> iProp Σ) :=
    (if in_range i n then
      ∃ old raw, ⌜val_to_loc raw = Some old ∧ has_layout_loc (base offset{void*}ₗ i) void*⌝ ∗
        (base offset{void*}ₗ i) ↦ raw ∗
        ((base offset{void*}ₗ i) ↦ val_of_loc q -∗ object_type p t -∗ type_flags t flags -∗
          list_header p base n cap -∗ WP Call (Val xdec) [Val raw] {{ _, Φ (i2v 0 i32) }})
    else object_type p t -∗ type_flags t flags -∗ list_header p base n cap -∗
      WP call_ptr xdec q {{ _, WP setitem_error env msg {{ _, Φ (i2v (-1) i32) }} }})%I.

  Theorem wp_PyList_SetItem_raw env msg xdec api p t flags base n cap iv i q Φ :
    feature flags (1 ≪ 25) = true -> val_to_Z iv i64 = Some i -> 0 ≤ n ->
    fntbl_entry api (setitem_body env msg xdec) -∗ array_checks env -∗
    valid_index_at (idx_valid env) i -∗ object_type p t -∗ type_flags t flags -∗
    list_header p base n cap -∗ setitem_step env msg xdec p t flags base n cap i q Φ -∗
    WP call_three api p iv q {{ Φ }}.
  Proof.
    iIntros (Hflag Hiv Hbound) "#Hfn #Hchecks #Hguard Hp Hflags (Hn & Hcap & Hitems) Hnext".
    iApply (wp_setitem_frame _ _ _ _ _ _ _ _ _ Hiv with "Hfn").
    iIntros (f Ha Hb Hc) "Ha Hb Hc Hs Hm Hr".
    iApply (wps_setitem_check _ _ _ _ _ _ _ n _ _ _ Ha Hb Hflag Hiv Hbound
      with "Hchecks Hguard Hp Hflags Hn Ha Hb Hs").
    iIntros (Hs) "Hp Hflags Hn Ha Hb Hs".
    rewrite /setitem_step. destruct (in_range i n).
    - iDestruct "Hnext" as (old raw [Hraw Hslot]) "[Hold Hnext]". setitem_jump.
      iApply (wps_setitem_exchange_raw _ _ _ _ _ _ _ _ _ _ _ _ Hs Hb Hc Hiv Hraw Hslot
        with "Hs Hb Hc Hm Hitems Hold").
      iIntros (Hm) "Hs Hb Hc Hm Hitems Hq".
      iPoseProof ("Hnext" with "Hq Hp Hflags [$Hn $Hcap $Hitems]") as "Hdrop".
      iApply (wps_drop_value _ _ _ _ _ _ _ _ Hm Hraw with "Hm Hdrop"). iIntros "Hm HΦ".
      by iApply (wps_setitem_return _ _ _ _ _ 0 with "Ha Hb Hc Hs Hm Hr HΦ").
    - setitem_jump.
      iPoseProof ("Hnext" with "Hp Hflags [$Hn $Hcap $Hitems]") as "Hdrop".
      iApply (wps_drop_local _ _ _ _ _ _ _ Hc with "Hc Hdrop"). iIntros "Hc Herror".
      wps_bind. iApply (wp_wand with "Herror"). iIntros (ignored) "HΦ".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
      iPoseProof (forget_int _ _ _ _ Hb Hiv with "Hb") as "Hb".
      by iApply (wps_setitem_return _ _ _ _ _ (-1) with "Ha Hb Hc Hs Hm Hr HΦ").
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
    iIntros (Hflag Hiv ->) "Hfn Hchecks Hguard Hp Hflags Hheader Hslots Hnext".
    iApply (wp_PyList_SetItem_raw _ _ _ _ _ _ _ _ (length xs) _ _ _ _ _ Hflag Hiv ltac:(lia)
      with "Hfn Hchecks Hguard Hp Hflags Hheader").
    rewrite /setitem_continuation /setitem_step.
    have Hbounds := at_index_none xs i.
    destruct (at_index xs i) as [old|] eqn:Hindex.
    - have Hhit : in_range i (length xs) = true by destruct (in_range i (length xs)); naive_solver.
      rewrite Hhit.
      iDestruct (list_slots_replace token _ _ _ _ _ q Hindex with "Hslots") as "(%Hslot & Hold & Hclose)".
      iExists old, (val_of_loc old). iFrame "Hold".
      iSplit; first by iPureIntro; split; first apply val_to_of_loc.
      iIntros "Hq Hp Hflags Hheader". by iApply ("Hnext" with "Hp Hflags Hheader (Hclose Hq)").
    - rewrite (proj1 Hbounds eq_refl). iIntros "Hp Hflags Hheader".
      by iApply ("Hnext" with "Hp Hflags Hheader Hslots").
  Qed.
End SetItem.
