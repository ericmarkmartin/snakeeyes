From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Iris Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory.
From SnakeEyes.CPython Require Import MemoryTable MemoryApi RawMemoryCode RawMemoryBlock RawMemoryOps.

Local Open Scope Z_scope.

Definition positive_input (old : option val) := old ≠ Some [].

Lemma physical_input_positive old physical :
  raw_input old physical -> positive_input physical.
Proof.
  rewrite /positive_input. destruct old as [[|x xs]|]; simpl.
  - by intros [b ->].
  - by intros ->.
  - by intros ->.
Qed.

Lemma size_arg_nonnegative v n : size_arg v n -> 0 ≤ n.
Proof.
  intros Hv. have Hrange := val_to_Z_in_range _ _ _ Hv. exact (proj1 Hrange).
Qed.

Section Backend.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable d : allocation_domain.
  Local Notation old_block := (input_block NULL_loc (owned_block token) d).

  (* CPython takes care of oversized requests and of zero before
     calling the C library. The external contracts only see positive
     extents, including the old allocation supplied to realloc or free. *)
  Definition libc_malloc (api : loc) : iProp Σ :=
    (□ ∀ v n, ⌜size_arg v n⌝ -∗ ⌜0 < n ≤ max_int ssize_t⌝ -∗
      WP Call (Val api) [Val v] {{ delivered token d (Uninitialized n) }})%I.

  Definition libc_calloc (api : loc) : iProp Σ :=
    (□ ∀ u v n k, ⌜size_arg u n⌝ -∗ ⌜size_arg v k⌝ -∗ ⌜0 < n * k ≤ max_int ssize_t⌝ -∗
      WP Call (Val api) [Val u;Val v] {{ delivered token d (Zeroed n k) }})%I.

  Definition libc_realloc api : iProp Σ :=
    (□ ∀ p v old n, ⌜size_arg v n⌝ -∗ ⌜0 < n ≤ max_int ssize_t⌝ -∗
      ⌜positive_input old⌝ -∗ old_block p old -∗
      WP call_index api p v {{ resize_result token d p old n }})%I.

  Definition libc_free api : iProp Σ :=
    (□ ∀ p old, ⌜positive_input old⌝ -∗ old_block p old -∗ WP call_ptr api p {{ _, emp }})%I.

  Variable tbl : allocator_table.
  Local Notation logical := (raw_ticket token).

  Theorem wp_raw_malloc api :
    fntbl_entry (mem_malloc tbl) (impl__PyMem_RawMalloc api) -∗
    libc_malloc api -∗ malloc_callback logical d tbl.
  Proof.
    iIntros "#Hfn #Hlib !>" (v n Hv Hsmall).
    have Hn := size_arg_nonnegative _ _ Hv.
    iApply (wp__PyMem_RawMalloc _ _ _ _ _ _ Hv with "Hfn"). iIntros (x Hx).
    iPoseProof ("Hlib" $! x (raw_extent n) with "[] []") as "Hcall";
      [done|by iPureIntro; apply raw_positive|].
    iApply (wp_wand with "Hcall"). iIntros (r) "Hr".
    by iApply (deliver_extent token d (Uninitialized n) with "Hr").
  Qed.

  Theorem wp_raw_calloc api :
    fntbl_entry (mem_calloc tbl) (impl__PyMem_RawCalloc api) -∗
    libc_calloc api -∗ calloc_callback logical d tbl.
  Proof.
    iIntros "#Hfn #Hlib !>" (u v n k Hu Hv Hsmall).
    have Hn := size_arg_nonnegative _ _ Hu. have Hk := size_arg_nonnegative _ _ Hv.
    iApply (wp__PyMem_RawCalloc _ _ _ _ _ _ _ _ Hu Hv with "Hfn"). iIntros (x y Hx Hy).
    iPoseProof ("Hlib" $! x y (raw_factor n k) (raw_factor k n) with "[] [] []") as "Hcall";
      [done|done| |].
    { iPureIntro. rewrite raw_product. apply raw_positive. split; last done. by apply Z.mul_nonneg_nonneg. }
    iApply (wp_wand with "Hcall"). iIntros (r) "Hr".
    by iApply (deliver_extent token d (Zeroed n k) with "Hr").
  Qed.

  Theorem wp_raw_realloc api :
    fntbl_entry (mem_realloc tbl) (impl__PyMem_RawRealloc api) -∗
    libc_realloc api -∗ realloc_callback logical d tbl.
  Proof.
    iIntros "#Hfn #Hlib !>" (p v old n Hv Hsmall) "Hold".
    have Hn := size_arg_nonnegative _ _ Hv.
    iApply (wp__PyMem_RawRealloc _ _ _ _ _ _ _ Hv with "Hfn"). iIntros (x Hx).
    iEval (rewrite recover_input) in "Hold".
    iDestruct "Hold" as (physical Hback) "Hold".
    iPoseProof ("Hlib" $! p x physical (raw_extent n) with "[] [] [] Hold") as "Hcall";
      [done|by iPureIntro; apply raw_positive|by iPureIntro; apply (physical_input_positive old)|].
    iApply (wp_wand with "Hcall"). iIntros (r) "Hr".
    by iApply (resize_extent _ _ _ _ _ _ _ Hback with "Hr").
  Qed.

  Theorem wp_raw_free api :
    fntbl_entry (mem_free tbl) (impl__PyMem_RawFree api) -∗
    libc_free api -∗ free_callback logical d tbl.
  Proof.
    iIntros "#Hfn #Hlib !>" (p old) "Hold".
    iEval (rewrite recover_input) in "Hold".
    iDestruct "Hold" as (physical Hback) "Hold".
    iApply (wp__PyMem_RawFree with "Hfn").
    iApply ("Hlib" with "[] Hold"). by iPureIntro; apply (physical_input_positive old).
  Qed.
End Backend.
