From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Iris Require Import StaticStorage.
From SnakeEyes.CAPI Require Import MethodDef.
From SnakeEyes.CPython Require Import Fields MemoryCode.

Local Open Scope string_scope.

Inductive memory_op := MallocOp | CallocOp | ReallocOp | FreeOp.

Definition domain_name d :=
  match d with RawDomain => "raw" | MemDomain => "mem" | ObjectDomain => "obj" end.
Definition op_name op :=
  match op with MallocOp => "malloc" | CallocOp => "calloc" | ReallocOp => "realloc" | FreeOp => "free" end.

Record allocator_table := AllocatorTable {
  mem_context : loc;
  mem_malloc : loc;
  mem_calloc : loc;
  mem_realloc : loc;
  mem_free : loc;
}.

Definition mem_callback tbl op :=
  match op with
  | MallocOp => mem_malloc tbl
  | CallocOp => mem_calloc tbl
  | ReallocOp => mem_realloc tbl
  | FreeOp => mem_free tbl
  end.

Definition allocator_root rt := rt at{struct_runtime}ₗ "allocators".
Definition allocator_standard rt := (allocator_root rt) at{struct__pymem_allocators}ₗ "standard".
Definition allocator_address rt d :=
  (allocator_standard rt) at{struct_standard_allocators}ₗ (domain_name d).
Definition allocator_expr (rt : loc) d :=
  ((((Val rt) at{struct_runtime} "allocators") at{struct__pymem_allocators} "standard")
      at{struct_standard_allocators} (domain_name d))%E.

Lemma allocator_layout :
  Z.of_nat (ly_size struct_runtime) = 283408%Z /\
  offset_of (sl_members struct_runtime) "allocators" = Some 696%nat /\
  ly_size struct__pymem_allocators = 304%nat /\
  offset_of (sl_members struct__pymem_allocators) "standard" = Some 8%nat /\
  ly_size struct_standard_allocators = 120%nat /\
  offset_of (sl_members struct_standard_allocators) "raw" = Some 0%nat /\
  offset_of (sl_members struct_standard_allocators) "mem" = Some 40%nat /\
  offset_of (sl_members struct_standard_allocators) "obj" = Some 80%nat /\
  ly_size struct_allocator = 40%nat /\
  offset_of (sl_members struct_allocator) "ctx" = Some 0%nat /\
  offset_of (sl_members struct_allocator) "malloc" = Some 8%nat /\
  offset_of (sl_members struct_allocator) "calloc" = Some 16%nat /\
  offset_of (sl_members struct_allocator) "realloc" = Some 24%nat /\
  offset_of (sl_members struct_allocator) "free" = Some 32%nat.
Proof. vm_compute. done. Qed.

Section Table.
  Context `{!refinedcG Σ}.

  Definition allocator_bounds rt d : iProp Σ :=
    (loc_in_bounds rt (ly_size struct_runtime) ∗
     loc_in_bounds (allocator_root rt) (ly_size struct__pymem_allocators) ∗
     loc_in_bounds (allocator_standard rt) (ly_size struct_standard_allocators) ∗
     loc_in_bounds (allocator_address rt d) (ly_size struct_allocator))%I.

  Definition allocator_cell rt d field q value :=
    MethodDef.pointer ((allocator_address rt d) at{struct_allocator}ₗ field) q value.

  Definition allocator_fields rt d tbl q : iProp Σ :=
    (allocator_bounds rt d ∗ allocator_cell rt d "ctx" q (mem_context tbl) ∗
     allocator_cell rt d "malloc" q (mem_malloc tbl) ∗
     allocator_cell rt d "calloc" q (mem_calloc tbl) ∗
     allocator_cell rt d "realloc" q (mem_realloc tbl) ∗
     allocator_cell rt d "free" q (mem_free tbl))%I.

  Definition fixed_allocator N rt d tbl := pinned N (allocator_fields rt d tbl).

  Lemma allocator_share rt d tbl q :
    allocator_fields rt d tbl q -∗
    allocator_fields rt d tbl (q/2) ∗ allocator_fields rt d tbl (q/2).
  Proof.
    iIntros "(#Hb & Hctx & Hm & Hc & Hr & Hf)".
    iDestruct (pointer_split with "Hctx") as "[Hctx Hctx']".
    iDestruct (pointer_split with "Hm") as "[Hm Hm']".
    iDestruct (pointer_split with "Hc") as "[Hc Hc']".
    iDestruct (pointer_split with "Hr") as "[Hr Hr']".
    iDestruct (pointer_split with "Hf") as "[Hf Hf']".
    iSplitL "Hctx Hm Hc Hr Hf"; by iFrame "Hb ∗".
  Qed.

  Lemma pin_allocator N rt d tbl q :
    allocator_fields rt d tbl q ={⊤}=∗ fixed_allocator N rt d tbl.
  Proof. apply pin_storage. Qed.

  Definition slots rt d tbl op : iProp Σ :=
    (allocator_bounds rt d ∗
     ptr_field (allocator_address rt d) struct_allocator "ctx" (mem_context tbl) ∗
     ptr_field (allocator_address rt d) struct_allocator (op_name op) (mem_callback tbl op))%I.

  Lemma allocator_slots rt d tbl op q :
    allocator_fields rt d tbl q -∗ slots rt d tbl op.
  Proof.
    iIntros "(#Hb & [%Hctx Hctx] & Hm & Hc & Hr & Hf)".
    iDestruct "Hb" as "(#Hrt & #Hroot & #Hstd & #Htable)".
    iSplitR; first by iFrame "#".
    iSplitL "Hctx".
    { iFrame "Htable". iSplit; first done. by iExists q. }
    iAssert (allocator_cell rt d (op_name op) q (mem_callback tbl op)) with "[Hm Hc Hr Hf]"
      as "[%Hfn Hfn]"; first by destruct op.
    iFrame "Htable". iSplit; first done. by iExists q.
  Qed.

  Lemma read_slots N rt d tbl op :
    fixed_allocator N rt d tbl ={⊤}=∗ ▷ slots rt d tbl op.
  Proof.
    iIntros "#Htable".
    iMod (read_pinned _ _ (allocator_share rt d tbl) with "Htable") as (q) "Hfields".
    iModIntro. iNext. by iApply (allocator_slots with "Hfields").
  Qed.
End Table.
