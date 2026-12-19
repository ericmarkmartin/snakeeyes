From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeSegment NativeExecute.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import EchoPath NestedInstance VectorServices DispatchHeap
  DispatchInstance ReleaseCode ThreadStorage ThreadRejection IndicatorInstance RaiseCompletion.

Local Open Scope Z_scope.

Definition raise_table :=
  {| st_heap := full_heap;
     st_fntbl := <[384 := setter_body 400]>
       (<[400 := impl_Py_XDECREF (fn_loc 416)]> indicator_table.(st_fntbl)) |}.

Lemma raise_link : setter_link 384 400 416 raise_table.
Proof. by split. Qed.

Definition raise_expr :=
  Call (Val (fn_loc 384)) (Val <$> pair_values (dispatch_thread dispatch_sites) (handle 7)).

(* Both parameters and old_exc are live when Py_XDECREF allocates
   its one pointer slot. Only four stack identities are needed. *)
Definition raise_trial :=
  execute 48 (echo_slot 20 <$> seq 0 4) raise_expr raise_table.

Definition raise_end :=
  {| st_heap :=
       {| hs_heap := (install_error raise_table).(st_heap).(hs_heap);
          hs_allocs := foldr (dead_slot 20) (hs_allocs full_heap) (seq 0 4) |};
     st_fntbl := raise_table.(st_fntbl) |}.

Lemma raise_path :
  advances (setter_call 384 (dispatch_thread dispatch_sites) (handle 7)) raise_table
    (of_val VOID) raise_end.
Proof.
  refine (exact_segment _ _ raise_trial _ raise_end _ eq_refl).
  vm_compute. repeat split.
Qed.

Lemma raise_history :
  raise_end.(st_heap).(hs_allocs) ⊆ (argument_result thread_base).(hs_allocs).
Proof.
  unfold raise_end, argument_result, full_heap, argument_heap.
  cbn [st_heap hs_allocs seq foldr dead_slot].
  repeat apply insert_mono.
  etrans; last apply insert_subseteq; last done.
  etrans; last apply insert_subseteq; last done.
  by apply insert_subseteq.
Qed.
