From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeSpace NativeSegment NativeExecute.
From SnakeEyes.CPython Require Import Probe VectorProbe VectorProbeInstance.

Local Open Scope Z_scope.

(* Four slots in the probe, one in Py_TYPE and three in HasFeature.
   Only a vectorcall class takes the four additional memcpy slots. *)
Definition probe_slot (i : nat) := slot (20 + i) (4096 + 16 * i).
Definition probe_dead (i : nat) (m : allocs) :=
  <[20 + i := Allocation (probe_slot i).2 bytes_per_addr false StackAlloc]> m.
Definition probe_slots s := seq 0 (if s is Disabled then 8 else 12).

Definition probe_trial s :=
  execute 112 (probe_slot <$> probe_slots s)
    (Call (Val (fn_loc 192)) [Val probe_object]) (probe_start s).

Definition probe_end s :=
  {| st_heap :=
       {| hs_heap := (probe_heap s).(hs_heap);
          hs_allocs := foldr probe_dead (probe_heap s).(hs_allocs) (probe_slots s) |};
     st_fntbl := (probe_start s).(st_fntbl) |}.

Definition probe_steps s :=
  advances (vector_probe 192 probe_object) (probe_start s)
    (of_val (val_of_loc (pointer (probe_target s)))) (probe_end s).

Lemma probe_disabled : probe_steps Disabled.
Proof.
  refine (exact_segment _ _ (probe_trial Disabled) _ (probe_end Disabled) _ eq_refl).
  vm_compute. repeat split.
Qed.
