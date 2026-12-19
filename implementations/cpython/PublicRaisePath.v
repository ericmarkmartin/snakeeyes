From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeSegment NativeExecute NativeReserve.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import EchoPath NestedInstance ExceptionCode VectorServices
  DispatchHeap DispatchInstance ThreadInstance ThreadStorage ThreadRejection IndicatorInstance
  RaisePath PublicRaise.

Local Open Scope Z_scope.

Definition public_table :=
  {| st_heap := full_heap;
     st_fntbl := <[432 := impl_PyErr_SetRaisedException (fn_loc 384) (fn_loc 160)]>
       raise_table.(st_fntbl) |}.

Lemma public_linked : public_link 432 160 384 400 416 tls_here public_table.
Proof. by repeat split. Qed.

(* The public argument and local stay live while the internal
   setter and Py_XDECREF use four more pointer-sized slots. *)
Definition public_expr := Call (Val (fn_loc 432)) [Val (handle 7)].
Definition public_trial := execute 64 (echo_slot 20 <$> seq 0 6) public_expr public_table.

Definition dead_pointer (i : nat) (m : allocs) :=
  <[20 + i := Allocation (echo_slot 20 i).2 bytes_per_addr false StackAlloc]> m.

Definition public_end :=
  {| st_heap :=
       {| hs_heap := (install_error public_table).(st_heap).(hs_heap);
          hs_allocs := foldr dead_pointer (hs_allocs full_heap) (seq 0 6) |};
     st_fntbl := public_table.(st_fntbl) |}.

Lemma public_path :
  advances (public_setter 432 (handle 7)) public_table (of_val VOID) public_end.
Proof.
  refine (exact_segment _ _ public_trial _ public_end _ eq_refl).
  vm_compute. repeat split.
Qed.

Lemma public_limit : below public_end.(st_heap).(hs_allocs) 8192.
Proof.
  unfold public_end, full_heap, argument_heap.
  cbn [st_heap hs_allocs seq foldr dead_pointer].
  repeat (apply below_insert; first by vm_compute).
  intros i al. by rewrite lookup_empty.
Qed.
