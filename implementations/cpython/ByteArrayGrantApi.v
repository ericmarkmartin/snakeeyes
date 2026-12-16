From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory Indexed.
From SnakeEyes.CPython Require Import MemoryGC MemoryTable MemoryFrame MemoryOps
  MemoryApi ByteArrayGrant.

Local Open Scope Z_scope.

Definition grants_exports_zero (raw : val) :=
  length raw = 56%nat ∧ val_to_Z (drop 48 raw) i64 = Some 0.

Lemma zero_filled_array : grants_exports_zero (replicate 56 zero_byte).
Proof. done. Qed.

Section Allocator.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition array_grant_result (r : val) :=
    (∃ p, ⌜val_to_loc r = Some p⌝ ∗
      (⌜p = NULL_loc⌝ ∨ ∃ raw, ⌜p ≠ NULL_loc ∧ grants_exports_zero raw⌝ ∗
        owned_block (aligned_ticket token) ObjectDomain p raw))%I.

  (* A specialization of a malloc callback to a single request.
     The target is still PyObject_Malloc. Only an allocator with
     the additional initial-byte property can supply this premise. *)
  Definition array_grant_callback tbl :=
    (□ ∀ v, ⌜size_arg v 56⌝ -∗
      WP call_index (mem_malloc tbl) (mem_context tbl) v {{ array_grant_result }})%I.

  Definition array_grant_api (api : loc) :=
    (□ ∀ v : val, ⌜size_arg v 56⌝ -∗
      WP Call (Val api) [Val v] {{ array_grant_result }})%I.

  Lemma dispatch_array_grant N rt api tbl :
    fntbl_entry api (memory_body rt ObjectDomain MallocOp) -∗
    fixed_allocator N rt ObjectDomain tbl -∗ array_grant_callback tbl -∗
    array_grant_api api.
  Proof.
    iIntros "#Hapi #Htable #Hcallback !>" (v Hv).
    iMod (read_slots _ _ _ _ MallocOp with "Htable") as "Hslots".
    iApply (wp_domain_malloc _ _ _ _ _ 56 _ Hv with "Hapi Hslots").
    by iApply "Hcallback".
  Qed.
End Allocator.
