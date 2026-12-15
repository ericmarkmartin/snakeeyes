From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import MemoryCode MemoryTable MemoryDispatch.

Local Open Scope string_scope.

Definition memory_body rt d op :=
  match d, op with
  | RawDomain, MallocOp => impl_PyMem_RawMalloc rt
  | RawDomain, CallocOp => impl_PyMem_RawCalloc rt
  | RawDomain, ReallocOp => impl_PyMem_RawRealloc rt
  | RawDomain, FreeOp => impl_PyMem_RawFree rt
  | MemDomain, MallocOp => impl_PyMem_Malloc rt
  | MemDomain, CallocOp => impl_PyMem_Calloc rt
  | MemDomain, ReallocOp => impl_PyMem_Realloc rt
  | MemDomain, FreeOp => impl_PyMem_Free rt
  | ObjectDomain, MallocOp => impl_PyObject_Malloc rt
  | ObjectDomain, CallocOp => impl_PyObject_Calloc rt
  | ObjectDomain, ReallocOp => impl_PyObject_Realloc rt
  | ObjectDomain, FreeOp => impl_PyObject_Free rt
  end.

(* All three generated functions for each operation have the same
   control flow. Exactly one block selects the domain table. *)
Definition dispatch_block rt d op : stmt :=
  (match op with
  | MallocOp => Return (through_allocator rt d op [@{expr} use{IntOp u64} ("size")])
  | CallocOp => Return (through_allocator rt d op
      [@{expr} use{IntOp u64} ("nelem"); use{IntOp u64} ("elsize")])
  | ReallocOp => Return (through_allocator rt d op
      [@{expr} use{PtrOp} ("ptr"); use{IntOp u64} ("new_size")])
  | FreeOp =>
      (expr: (through_allocator rt d op [@{expr} use{PtrOp} ("ptr")]); Return (VOID))%E
  end)%E.

Definition shared_body rt d op :=
  let fn := memory_body rt RawDomain op in
  let arm := if op is FreeOp then "#0" else "#1" in
  {| f_args := f_args fn; f_local_vars := f_local_vars fn; f_init := f_init fn;
     f_code := <[arm := dispatch_block rt d op]> (f_code fn) |}.

Lemma memory_shared_body rt d op : memory_body rt d op = shared_body rt d op.
Proof. by destruct d, op. Qed.

Definition memory_blocks rt d op subst :=
  subst_stmt subst <$> f_code (shared_body rt d op).

Ltac memory_jump :=
  iApply wps_goto;
    [rewrite /memory_blocks lookup_fmap /shared_body /memory_body;
     cbn [impl_PyMem_RawMalloc impl_PyMem_RawCalloc impl_PyMem_RawRealloc impl_PyMem_RawFree f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.
