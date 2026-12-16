From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed Stack Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields BufferMethods GCLinkFields ReserveCells
  ListNewObject TupleCollectCode TupleLimit.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record tuple_allocator := TupleAllocator {
  tu_type : loc; tu_file : loc; tu_memory : loc; tu_bad : loc; tu_gc : loc; tu_pop : loc
}.

Definition tuple_alloc_body e :=
  impl_tuple_alloc (tu_type e) (tu_file e) (tu_memory e) (tu_bad e) (tu_gc e) (tu_pop e).

Definition tuple_alloc_blocks e (a b : loc) :=
  subst_stmt [("size", val_of_loc a); ("op", val_of_loc b)] <$> f_code (tuple_alloc_body e).

Ltac alloc_jump :=
  iApply wps_goto; [rewrite /tuple_alloc_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Allocation.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition tuple_alloc_post (a b : loc) Φ v :=
    (a ↦|it_layout i64| ∗ b ↦|void*| ∗ Φ v)%I.

  Lemma wps_alloc_done e a b n p Φ :
    number a n -∗ pointer_word b p -∗ Φ (val_of_loc p) -∗
    WPs Goto "#2" {{ tuple_alloc_blocks e a b, tuple_alloc_post a b Φ }}.
  Proof.
    iIntros "Ha [%Hb Hb] HΦ". alloc_jump. wps_bind.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb". iApply wps_return.
    iPoseProof (number_layout with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". rewrite /tuple_alloc_post. by iFrame.
  Qed.

  Definition tuple_fallback e iv n Φ :=
    (if decide (n > tuple_limit)
     then WP Call (Val (tu_memory e)) [] {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗ Φ r }}
     else WP call_index (tu_gc e) (tu_type e) iv
       {{ list_allocation (Φ (val_of_loc NULL_loc)) (λ p, Φ (val_of_loc p)) }})%I.

  Lemma wps_alloc_fallback e a b iv n Φ :
    has_layout_loc a (it_layout i64) -> val_to_Z iv i64 = Some n -> 0 ≤ n ->
    a ↦ iv -∗ b ↦|void*| -∗ tuple_fallback e iv n Φ -∗
    WPs Goto "#3" {{ tuple_alloc_blocks e a b, tuple_alloc_post a b Φ }}.
  Proof.
    iIntros (Ha Hv Hn) "Ha Hb Hfallback". alloc_jump. wps_bind.
    iApply (wp_tuple_overflow _ _ _ _ Ha Hv Hn with "Ha"). iIntros "Ha".
    rewrite /tuple_fallback. destruct (decide (n > tuple_limit)) as [Hover|Hfit].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      alloc_jump. wps_bind. iApply wp_operand.
      iApply (wp_wand with "Hfallback"). iIntros (v) "[-> HΦ]".
      iApply wp_cast_loc; first apply val_to_of_loc. iNext. iApply wps_return.
      iPoseProof (number_layout a n with "[Ha]") as "Ha"; first by iExists iv; iFrame.
      rewrite /tuple_alloc_post. by iFrame.
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      alloc_jump. alloc_jump. wps_bind. iApply wp_operand.
      iApply wp_call_bind. iApply @wp_value. simpl. rewrite /AddrOf. iApply @wp_value.
      iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hfallback"). iIntros (v) "Hresult".
      iDestruct "Hresult" as (p ->) "[Htest Hresult]".
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
      iIntros (Hb) "Hb". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_pointer_null with "Htest"). destruct (decide (p = NULL_loc)) as [->|Hne].
      + rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
        alloc_jump. iApply wps_return.
        iPoseProof (number_layout a n with "[Ha]") as "Ha"; first by iExists iv; iFrame.
        iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". rewrite /tuple_alloc_post. by iFrame.
      + rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        alloc_jump. iApply (wps_alloc_done e a b n p Φ with "[Ha] [$Hb] Hresult"); last done.
        iExists iv. by iFrame.
  Qed.

  Definition tuple_request e iv n Φ :=
    (if decide (n < 0)
     then WP Call (Val (tu_bad e)) [Val (tu_file e); Val (i2v 38 i32)] {{ _, Φ (val_of_loc NULL_loc) }}
     else WP Call (Val (tu_pop e)) [Val iv]
       {{ list_allocation (tuple_fallback e iv n Φ) (λ p, Φ (val_of_loc p)) }})%I.

  (* A cache hit bypasses the allocation-size test. The empty singleton
     is selected by the caller, before entering tuple_alloc. *)
  Lemma wp_tuple_alloc e api iv n Φ :
    val_to_Z iv i64 = Some n -> fntbl_entry api (tuple_alloc_body e) -∗
    tuple_request e iv n Φ -∗ WP Call (Val api) [Val iv] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hapi Hbody".
    iApply (wp_call (val_of_loc api) [iv] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|? ?]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "[Hb _]".
      iExists (tuple_alloc_post a b Φ). iSplitL; last first.
      { iIntros (v) "(Ha & Hb & HΦ)". by iFrame. }
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha").
      iIntros "Ha". iApply wp_right_operand.
      iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
      iApply (wp_int_lt _ _ _ n 0); [done|done|]. iNext.
      rewrite /tuple_request. destruct (decide (n < 0)) as [Hneg|Hok].
      + rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
        iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
        wps_bind. rewrite /AddrOf. iApply (wp_wand with "Hbody"). iIntros (v) "HΦ".
        iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
        iPoseProof (number_layout a n with "[Ha]") as "Ha"; first by iExists iv; iFrame.
        rewrite /tuple_alloc_post. by iFrame.
      + rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        iApply wps_goto; first done. iNext. iApply wps_goto; first done. iNext.
        rewrite /subst_stmt /subst_l /subst /=.
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
        iApply (wp_wand with "Hbody"). iIntros (v) "Hresult".
        iDestruct "Hresult" as (p ->) "[Htest Hresult]".
        iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
        iIntros (Hb) "Hb". wps_bind. iApply wp_left_operand.
        iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
        iApply (wp_pointer_null with "Htest"). destruct (decide (p = NULL_loc)) as [->|Hne].
        * rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
          iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
          by iApply (wps_alloc_fallback e a b iv n Φ Ha Hv ltac:(lia) with "Ha Hb Hresult").
        * rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
          iApply wps_goto; first done. iNext.
          iApply (wps_alloc_done e a b n p Φ with "[Ha] [$Hb] Hresult"); last done.
          iExists iv. by iFrame.
  Qed.
End Allocation.
