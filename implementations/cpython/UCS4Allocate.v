From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory Stack Branch.
From SnakeEyes.CPython Require Import UCS4Frame UCS4Entry UCS4Header UCS4Room UCS4Tail
  UCS4Arithmetic UCS4Request IntegerCell ReserveCells CFunctionClass
  UnicodeAllocation MemoryGC ReferenceWrappers.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Allocation.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_null_value_left v Φ :
    val_to_loc v = Some NULL_loc ->
    Φ (i2v 1 i32) -∗ WP BinOp (EqOp i32) PtrOp PtrOp (Val NULL_loc) (Val v) {{ Φ }}.
  Proof.
    iIntros (Hv) "HΦ". iApply (wp_binop_det_pure (i2v 1 i32)); last by iNext.
    intros σ result. split.
    - inversion 1; simplify_eq => //.
      revert select (val_to_loc (val_of_loc NULL_loc) = _).
      rewrite val_to_of_loc. intros [= <-].
      revert select (heap_loc_eq _ _ _ = _). rewrite heap_loc_eq_NULL_NULL.
      intros [= <-]. revert select (val_of_Z _ _ _ = _).
      rewrite val_of_Z_bool. by intros [= <-].
    - intros ->. eapply CmpOpPP;
        [apply val_to_of_loc|exact Hv|apply heap_loc_eq_NULL_NULL|done|done].
  Qed.

  (* The UCS-4 and wide-input constructors both compare a saved pointer
     to an integer zero cast on the left. Keep the failure resource
     available even when the return value has a noncanonical provenance. *)
  Lemma wps_unicode_space_left Q Ψ a v R K fail success join :
    a ↦|void*| -∗ unicode_space R K v -∗
    ((a ↦|void*| -∗ R -∗ WPs fail {{ Q, Ψ }}) ∧
     (∀ p, pointer_word a p -∗ K p -∗ WPs success {{ Q, Ψ }})) -∗
    WPs (Val a <-{PtrOp} Val v;
      if{IntOp i32, join}: BinOp (EqOp i32) PtrOp PtrOp
        (UnOp (CastOp PtrOp) (IntOp i32) (i2v 0 i32)) (use{PtrOp} (Val a))
      then fail else success) {{ Q, Ψ }}.
  Proof.
    iIntros "Ha Hspace Hnext".
    iDestruct "Hspace" as "[[%Hv HR]|Hok]".
    - iDestruct "Hnext" as "[Hnext _]".
      iApply (wps_store _ _ _ PtrOp with "Ha"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
      iIntros (Ha) "Ha". wps_bind. iApply wp_left_operand.
      iApply wp_cast_int_null; first done. iNext. iApply wp_right_operand.
      iApply (wp_reference_load _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iApply (wp_null_value_left _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply ("Hnext" with "[Ha] HR"). by iApply (forget_reference _ _ _ Ha Hv with "Ha").
    - iDestruct "Hnext" as "[_ Hnext]".
      iDestruct "Hok" as (p [-> Hnz]) "[Hpre Halloc]".
      iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
      iIntros (Ha) "Ha". wps_bind. iApply wp_left_operand.
      iApply wp_cast_int_null; first done. iNext. iApply wp_right_operand.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_null_left with "Hpre"). rewrite bool_decide_false; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply ("Hnext" with "[$Ha] Halloc").
  Qed.

  Lemma wps_ucs_allocated Q Ψ a v n fail success :
    a ↦|void*| -∗ unicode_space emp (ucs_alloc token n) v -∗
    ((a ↦|void*| -∗ WPs fail {{ Q, Ψ }}) ∧
     (∀ p, pointer_word a p -∗ ucs_alloc token n p -∗ WPs success {{ Q, Ψ }})) -∗
    WPs (Val a <-{PtrOp} Val v;
      if{IntOp i32, None}: BinOp (EqOp i32) PtrOp PtrOp
        (UnOp (CastOp PtrOp) (IntOp i32) (i2v 0 i32)) (use{PtrOp} (Val a))
      then fail else success) {{ Q, Ψ }}.
  Proof.
    iIntros "Ha Hspace Hnext".
    iApply (wps_unicode_space_left with "Ha Hspace"). iSplit.
    - iDestruct "Hnext" as "[Hfail _]". iIntros "Ha _". by iApply "Hfail".
    - by iDestruct "Hnext" as "[_ $]".
  Qed.

  (* Both overflow and allocation failure call PyErr_NoMemory and then
     return NULL regardless of that helper's result. *)
  Lemma wps_ucs_allocate e f cap d width n need flag Φ :
    ucs_counts f cap (Z.of_nat need) -∗ ucs_data f NULL_loc d width n flag -∗ worker_space f -∗
    (⌜Z.of_nat need ≤ ucs_limit⌝ -∗ malloc_api (aligned_ticket token) MemDomain (uc_malloc e)) -∗
    ((WP Call (Val (uc_nomem e)) [] {{ _, Φ (val_of_loc NULL_loc) }}) ∧
      (∀ p, ucs_alloc token need p -∗ ucs_idle f -∗ ucs_data f p d width n flag -∗
        worker_space f -∗ WPs Goto "#2" {{ ucs_blocks e f, ucs_post f Φ }})) -∗
    WPs Goto "#31" {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros "(Ha & Hcap & Hneed) (Hp & Hd & Hk & Hn & Hflag) Hworker Hmalloc Hnext".
    iDestruct (forget_word with "Hp") as "Hp". ucs_jump. wps_bind.
    iApply (wp_ucs_request token e f need with "Hneed Hmalloc"). iIntros (v) "Hneed Hspace".
    iApply (wps_ucs_allocated with "Hp Hspace"). iSplit.
    - iIntros "Hp". iDestruct "Hnext" as "[Hoom _]". ucs_jump. wps_bind.
      iApply (wp_wand with "Hoom"). iIntros (r) "Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iDestruct (forget_integer with "Hcap") as "Hcap".
      iDestruct (forget_integer with "Hneed") as "Hneed".
      iDestruct (forget_word with "Hd") as "Hd".
      iDestruct (forget_integer with "Hk") as "Hk".
      iDestruct (forget_integer with "Hn") as "Hn".
      iDestruct (forget_integer with "Hflag") as "Hflag".
      iApply wps_return. by iFrame.
    - iIntros (p) "Hp Halloc". iDestruct "Hnext" as "[_ Hcopy]". ucs_jump.
      iApply ("Hcopy" with "Halloc [Ha Hcap Hneed] [$Hp $Hd $Hk $Hn $Hflag] Hworker").
      by iApply (forget_ucs_counts f cap (Z.of_nat need) with "[$Ha $Hcap $Hneed]").
  Qed.
End Allocation.
