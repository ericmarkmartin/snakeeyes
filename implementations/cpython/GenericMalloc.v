From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Branch Memory.
From SnakeEyes.CPython Require Import Fields Thread ReferenceWrappers InitFrame GenericCode
  GenericFrame GenericWorker.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Malloc.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The same client resources are available on either path. A
     successful allocation transfers its complete ticket and bytes. *)
  Definition worker_cases d f h i bytes prefix (Φ : val -> iProp Σ) : iProp Σ :=
    ((WP Call (Val (report_oom (generic_init d))) [] {{ Φ }}) ∧
     (∀ p data, ⌜p ≠ NULL_loc ∧ Z.of_nat (length data) = (bytes + prefix)%Z⌝ -∗
        ⌜has_layout_loc (var_alloc f) void*⌝ -∗ var_alloc f ↦ val_of_loc p -∗
        var_obj f ↦|void*| -∗ worker_input f h i -∗ worker_lengths f bytes prefix -∗
        owned_block token ObjectDomain p data -∗
        WPs Goto "#2" {{ worker_blocks d f, worker_post f Φ }}))%I.

  Lemma wps_worker_malloc d f malloc h i n bytes prefix Φ :
    val_to_Z i i64 = Some n -> (bytes + prefix)%Z ∈ u64 ->
    fntbl_entry (generic_malloc d) (impl__PyObject_MallocWithType malloc) -∗
    malloc_api token ObjectDomain malloc -∗
    worker_input f h i -∗ worker_lengths f bytes prefix -∗
    var_alloc f ↦|void*| -∗ var_obj f ↦|void*| -∗ worker_cases d f h i bytes prefix Φ -∗
    WPs Goto "#1" {{ worker_blocks d f, worker_post f Φ }}.
  Proof.
    iIntros (Hi Hsum) "Hfn Hmalloc [%Hargs [Ha Hb]] Hlen Hp Ho Hcases".
    iDestruct "Hlen" as (v u (Hs & Hv & Hk & Hu)) "[Hs Hk]".
    worker_jump. wps_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ (proj1 Hargs) with "Ha"). iIntros "Ha".
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Hs Hv with "Hs"). iIntros "Hs".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hk Hu with "Hk"). iIntros "Hk".
    iApply (wp_int_arithop _ _ _ _ bytes prefix (bytes+prefix)%Z); [done|done|done|done|].
    iIntros (size Hsize). iNext.
    iAssert (worker_input f h i) with "[$Ha $Hb]" as "Hinput"; first done.
    iAssert (worker_lengths f bytes prefix) with "[Hs Hk]" as "Hlengths".
    { iExists v, u. by iFrame. }
    iPoseProof (wp__PyObject_MallocWithType _ _ _ _ _ _ (val_to_of_Z _ _ _ _ Hsize)
      with "Hfn Hmalloc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "H".
    iDestruct "H" as (p Hr) "Halloc".
    iApply (wp_cast_loc _ _ _ _ Hr). iNext.
    iApply (wps_store _ _ _ PtrOp with "Hp"); first exact (val_to_loc_length _ (ex_intro _ _ Hr)).
    iIntros (Hp) "Hp". wps_bind. iApply wp_left_operand.
    iApply (wp_reference_load _ _ _ _ Hp Hr with "Hp"). iIntros "Hp".
    iDestruct "Halloc" as "[->|Halloc]".
    - iApply (wp_is_null _ _ Hr). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      worker_jump. wps_bind. iDestruct "Hcases" as "[Hfail _]".
      iApply (wp_wand with "Hfail"). iIntros (v') "Hpost". iApply wps_return.
      iPoseProof (forget_reference _ _ _ Hp Hr with "Hp") as "Hp".
      by iApply (worker_finish _ _ _ _ _ _ _ _ Hi with "Hinput Hlengths Hp Ho Hpost").
    - iDestruct "Halloc" as (data [Hnz [_ [Hlen _]]]) "Hblock".
      iAssert (loc_in_bounds p 0) as "#Hbound".
      { iDestruct "Hblock" as "[_ Hbytes]".
        iPoseProof (heap_mapsto_loc_in_bounds with "Hbytes") as "#Hb".
        iApply (loc_in_bounds_shorten with "Hb"). lia. }
      destruct (val_of_to_loc _ _ Hr) as [->|[_ Heq]]; last contradiction.
      iApply (wp_test_nonnull with "Hbound"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      worker_jump. iDestruct "Hcases" as "[_ Hsuccess]".
      by iApply ("Hsuccess" $! p data with "[] [] Hp Ho Hinput Hlengths Hblock").
  Qed.
End Malloc.
