From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import IntegerCell MemoryGC UnicodeState UTF8ViewFields
  UnicodeInplaceSlot UnicodeInplaceMath.

Local Open Scope Z_scope.

(* A shared view borrows the data buffer. Only a separate cache
   carries its own allocation ticket in the memory domain. *)
Inductive uin_cache :=
  | UinEmpty
  | UinShared
  | UinSeparate (k : loc) (size : Z) (bytes : val).

Definition uin_cache_ptr d cache :=
  match cache with UinEmpty => NULL_loc | UinShared => d | UinSeparate k _ _ => k end.

Definition uin_cache_size n cache :=
  match cache with UinEmpty => 0 | UinShared => n | UinSeparate _ size _ => size end.

Definition uin_shared cache :=
  match cache with UinShared => true | _ => false end.

Definition uin_separate cache :=
  match cache with UinSeparate _ _ _ => true | _ => false end.

Definition uin_clean cache :=
  match cache with UinSeparate _ _ _ => UinEmpty | _ => cache end.

Section Fields.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition uin_side (d : loc) cache : iProp Σ :=
    match cache with
    | UinSeparate k size bytes =>
        ⌜k.2 ≠ d.2 ∧ length bytes ≠ 0%nat⌝ ∗ owned_block token MemDomain k bytes
    | _ => emp
    end.

  (* The two cache probes need a live data span and readable state,
     but do not depend on the allocator of the span. Carry its ticket
     and the state permission through the reads unchanged. *)
  Definition uin_storage p n d raw cache (state ticket : iProp Σ) :=
    (state ∗ view_cache p (uin_cache_ptr d cache) (uin_cache_size n cache) ∗
      (ticket ∗ d ↦ raw) ∗ uin_side d cache)%I.

  Definition uin_view p n d raw cache state ticket :=
    (uin_slot p d ∗ uin_storage p n d raw cache state ticket)%I.

  Definition uin_buffer d raw :=
    owned_block (aligned_ticket token) ObjectDomain d raw.

  Definition uin_fields p bits n d raw cache :=
    (state_byte p bits ∗ view_cache p (uin_cache_ptr d cache) (uin_cache_size n cache) ∗
     uin_buffer d raw ∗ uin_side d cache)%I.

  Definition uin_row p bits n d raw cache :=
    (uin_slot p d ∗ uin_fields p bits n d raw cache)%I.

  Definition uin_header p bits n d raw cache :=
    (integer_field (p +ₗ 16) i64 n ∗ uin_row p bits n d raw cache)%I.
End Fields.
