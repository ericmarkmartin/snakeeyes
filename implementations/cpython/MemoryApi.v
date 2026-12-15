From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Iris Require Import Contract Memory.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Memory.
From SnakeEyes.CPython Require Import MemoryTable MemoryFrame MemoryOps.

Local Open Scope Z_scope.

Section API.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable d : allocation_domain.
  Variable tbl : allocator_table.
  Local Notation old_block := (input_block NULL_loc (owned_block token) d).

  Definition delivered req (r : val) : iProp Σ :=
    (∃ p, ⌜val_to_loc r = Some p⌝ ∗
      alloc_post NULL_loc zero_byte (max_int ssize_t) (owned_block token) d req p)%I.

  Definition resize_result p old n (r : val) : iProp Σ :=
    (∃ q, ⌜val_to_loc r = Some q⌝ ∗
      realloc_post NULL_loc (max_int ssize_t) (owned_block token) d p old n q)%I.

  (* The configured callbacks only have obligations for requests
     that pass CPython's guards. The domain tracks which callback
     family owns each allocation ticket. *)
  Definition malloc_callback : iProp Σ :=
    (□ ∀ v n, ⌜size_arg v n⌝ -∗ ⌜n ≤ max_int ssize_t⌝ -∗
      WP call_index (mem_malloc tbl) (mem_context tbl) v {{ delivered (Uninitialized n) }})%I.

  Definition calloc_callback : iProp Σ :=
    (□ ∀ u v n k, ⌜size_arg u n⌝ -∗ ⌜size_arg v k⌝ -∗ ⌜n * k ≤ max_int ssize_t⌝ -∗
      WP Call (Val (mem_calloc tbl)) [Val (mem_context tbl);Val u;Val v]
        {{ delivered (Zeroed n k) }})%I.

  Definition realloc_callback : iProp Σ :=
    (□ ∀ (p : loc) v old n, ⌜size_arg v n⌝ -∗ ⌜n ≤ max_int ssize_t⌝ -∗ old_block p old -∗
      WP Call (Val (mem_realloc tbl)) [Val (mem_context tbl);Val p;Val v]
        {{ resize_result p old n }})%I.

  Definition free_callback : iProp Σ :=
    (□ ∀ p old, old_block p old -∗ WP call_pair (mem_free tbl) (mem_context tbl) p {{ _, emp }})%I.

  Theorem wp_malloc_api N rt api :
    fntbl_entry api (memory_body rt d MallocOp) -∗ fixed_allocator N rt d tbl -∗
    malloc_callback -∗ malloc_api token d api.
  Proof.
    iIntros "#Hapi #Htable #Hcallback !>" (v n Hv).
    iMod (read_slots _ _ _ _ MallocOp with "Htable") as "Hslots".
    iApply (wp_domain_malloc _ _ _ _ _ _ (delivered (Uninitialized n)) Hv with "Hapi Hslots").
    rewrite /memory_request. destruct (decide (n > max_int i64)) as [Hlarge|Hsmall].
    - iExists NULL_loc. iSplit; first by iPureIntro; apply val_to_of_loc. by iLeft.
    - iApply ("Hcallback" with "[] []"); first done. iPureIntro.
      change (n ≤ max_int i64). lia.
  Qed.

  Theorem wp_calloc_api N rt api :
    fntbl_entry api (memory_body rt d CallocOp) -∗ fixed_allocator N rt d tbl -∗
    calloc_callback -∗ calloc_api token d api.
  Proof.
    iIntros "#Hapi #Htable #Hcallback !>" (u v n k Hu Hv).
    iMod (read_slots _ _ _ _ CallocOp with "Htable") as "Hslots".
    iApply (wp_domain_calloc _ _ _ _ _ _ _ _ (delivered (Zeroed n k)) Hu Hv with "Hapi Hslots").
    rewrite /memory_request. destruct (decide (n * k > max_int i64)) as [Hlarge|Hsmall].
    - iExists NULL_loc. iSplit; first by iPureIntro; apply val_to_of_loc. by iLeft.
    - iApply ("Hcallback" with "[] [] []"); [done|done|]. iPureIntro.
      change (n * k ≤ max_int i64). lia.
  Qed.

  Theorem wp_realloc_api N rt api :
    fntbl_entry api (memory_body rt d ReallocOp) -∗ fixed_allocator N rt d tbl -∗
    realloc_callback -∗ realloc_api token d api.
  Proof.
    iIntros "#Hapi #Htable #Hcallback !>" (p v old n Hv) "Hold".
    iMod (read_slots _ _ _ _ ReallocOp with "Htable") as "Hslots".
    iApply (wp_domain_realloc _ _ _ _ _ _ _ (resize_result p old n) Hv with "Hapi Hslots").
    rewrite /memory_request. destruct (decide (n > max_int i64)) as [Hlarge|Hsmall].
    - iExists NULL_loc. iSplit; first by iPureIntro; apply val_to_of_loc.
      iLeft. by iFrame.
    - iApply ("Hcallback" with "[] [] Hold"); first done. iPureIntro.
      change (n ≤ max_int i64). lia.
  Qed.

  Theorem wp_free_api N rt api :
    fntbl_entry api (memory_body rt d FreeOp) -∗ fixed_allocator N rt d tbl -∗
    free_callback -∗ free_api token d api.
  Proof.
    iIntros "#Hapi #Htable #Hcallback !>" (p old) "Hold".
    iMod (read_slots _ _ _ _ FreeOp with "Htable") as "Hslots".
    iApply (wp_domain_free _ _ _ _ _ emp%I with "Hapi Hslots").
    by iApply ("Hcallback" with "Hold").
  Qed.
End API.
