From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeSpace NativeMachine NativeSegment NativeExecute NativeReserve.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import VectorProbeInstance DeliveryHeap DeliveryTable PublicRaise.

Local Open Scope Z_scope.

(* The suspended lookup may already have retired IDs 20 to 31.
   These six dead allocations belong to the public setter, its
   private helper and the call that drops the old null indicator. *)
Definition notice_slot (i : nat) := slot (60 + i) (6144 + 16 * i).
Definition notice_dead (i : nat) (m : allocs) :=
  <[60 + i := Allocation (notice_slot i).2 bytes_per_addr false StackAlloc]> m.
Definition delivery_end s :=
  {| st_heap :=
       {| hs_heap := (delivered_heap s).(hs_heap);
          hs_allocs := foldr notice_dead (delivery_heap s).(hs_allocs) (seq 0 6) |};
     st_fntbl := (delivery_table s).(st_fntbl) |}.

Definition notice_expr := Call (Val (fn_loc 432)) [Val delivery_error].
Definition notice_trial s := execute 64 (notice_slot <$> seq 0 6) notice_expr (delivery_table s).

Lemma delivery_path_seven s :
  advances (deliver_error 7%nat) (delivery_table s) (of_val VOID) (delivery_end s).
Proof.
  refine (exact_segment _ _ (notice_trial s) _ (delivery_end s) _ eq_refl).
  destruct s; vm_compute; repeat split.
Qed.
