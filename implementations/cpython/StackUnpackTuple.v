From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory Stack Branch Ssize.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers Thread TruthOps GCAllocRaw MemoryGC
  ReserveCells Payload DictCountCode PrependMemory VectorDictFrame KeywordProtocol
  StackUnpackFrame StackUnpackSize StackUnpackGuard StackUnpackAlloc.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Tuple.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition su_start dict e t src k slot n (m : nat) Φ names :=
    (∀ f base, su_params f t src n k slot -∗
      su_nkw f ↦|it_layout i64| -∗ su_max f ↦|it_layout i64| -∗
      pointer_word (su_names f) names -∗ pointer_word (su_stack f) base -∗
      su_copy_vars f -∗ pp_ticket token base (n + m) -∗ word_array base (S (n + m)) -∗
      WPs Goto "#3" {{ su_blocks dict e f, su_post f Φ }})%I.

  Definition su_tuple_request dict e t src k slot n (m : nat) Φ :=
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat m)⌝ -∗
      WP Call (Val (su_tuple e)) [Val v] {{ r,
        (⌜r = val_of_loc NULL_loc⌝ ∗ Φ (val_of_loc NULL_loc)) ∨
        ∃ names, ⌜r = val_of_loc names⌝ ∗ loc_in_bounds names 0 ∗
          su_start dict e t src k slot n m Φ names }})%I.

  (* Tuple allocation can run arbitrary effects. On the failure path
     the allocator gets back exactly the original uninitialized block.
     The names output and the input argument array remain untouched. *)
  Lemma wps_su_tuple dict e t src k slot n m Φ :
    free_api token MemDomain (su_free e) -∗
    su_tuple_request dict e t src k slot n m Φ -∗
    su_allocated token dict e t src k slot n m Φ.
  Proof.
    iIntros "#Hfree Htuple" (f base)
      "Hparams Hm Hmax Hnames [%Hb Hstack] Htmp Hticket Hheap".
    iDestruct "Hm" as (v [Hm Hv]) "Hm".
    su_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm".
    iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm".
    iApply (wp_wand with "(Htuple [])"); first done.
    iIntros (r) "Hcase". iDestruct "Hcase" as "[[-> Hnull]|Hok]".
    - iApply (wps_store _ _ _ PtrOp with "Hnames"); first apply val_of_loc_n_length.
      iIntros (Hnames) "Hnames". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hnames with "Hnames"). iIntros "Hnames".
      iApply (wp_is_null _ _ (val_to_of_loc _)). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      su_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hb with "Hstack"). iIntros "Hstack".
      iDestruct "Hheap" as (data Hdata _) "Hheap".
      iPoseProof (wp_free_block token MemDomain _ base data with "Hfree [Hheap Hticket]") as "Hcall".
      { iFrame "Hheap". by rewrite Hdata. }
      iApply (wp_wand with "Hcall"). iIntros (ignored) "_".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Hnames with "Hnames") as "Hnames".
      iPoseProof (forget_pointer _ _ Hb with "Hstack") as "Hstack".
      iPoseProof (su_forget with "Hparams") as "Hargs". by iFrame.
    - iDestruct "Hok" as (names ->) "[#Hbounds Hstart]".
      iApply (wps_store _ _ _ PtrOp with "Hnames"); first apply val_of_loc_n_length.
      iIntros (Hnames) "Hnames". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hnames with "Hnames"). iIntros "Hnames".
      iApply (wp_test_nonnull with "Hbounds"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      su_jump. by iApply ("Hstart" with "Hparams Hm Hmax [$Hnames] [$Hstack] Htmp Hticket Hheap").
  Qed.

  (* The overflow branch does not require either allocator. On a
     request that fits, the same resources can support the alternatives
     of a failed allocation and a call to the tuple service. *)
  Lemma wp_unpack_storage dict e t src v k slot n (m : nat) Φ :
    val_to_Z v i64 = Some (Z.of_nat n) ->
    fntbl_entry (vk_unpack dict) (su_body dict e) -∗
    fntbl_entry (vk_size dict) impl_PyDict_GET_SIZE -∗ dict_size k m -∗
    (dict_size k m -∗ su_report e t Φ ∧
      (⌜su_over n m = false⌝ -∗
        malloc_api (aligned_ticket token) MemDomain (su_malloc e) ∗
        free_api token MemDomain (su_free e) ∗ su_tuple_request dict e t src k slot n m Φ)) -∗
    WP kw_unpack_call dict t src v k slot {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hsize Hdict Hnext".
    iApply (wp_su_guard _ _ _ _ _ _ _ _ _ _ Hv with "Hfn Hsize Hdict").
    iIntros "Hdict". iSpecialize ("Hnext" with "Hdict").
    destruct (su_over n m) eqn:Hfit; first by iDestruct "Hnext" as "[$ _]".
    iAssert (malloc_api (aligned_ticket token) MemDomain (su_malloc e)) as "#Halloc".
    { iDestruct "Hnext" as "[_ Hrest]".
      by iDestruct ("Hrest" with "[]") as "[$ _]". }
    iApply (wps_su_allocate _ _ _ _ _ _ _ _ _ _ Hfit with "Halloc").
    iSplit; first by iDestruct "Hnext" as "[$ _]".
    iDestruct "Hnext" as "[_ Hrest]".
    iDestruct ("Hrest" with "[]") as "(_ & Hfree & Htuple)"; first done.
    by iApply (wps_su_tuple with "Hfree Htuple").
  Qed.
End Tuple.
