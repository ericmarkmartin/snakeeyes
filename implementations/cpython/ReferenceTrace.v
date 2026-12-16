From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields GCNewCode GCReference.

Local Open Scope string_scope.

(* The two expansions of _PyReftracerTrack have the same control flow
   and differ only at the event argument. Record the four actual lookup
   obligations. The surrounding caller supplies the continuation at #3. *)
Record trace_site (rt a tr d : loc) (destroy : bool) (blocks : gmap label stmt) : Prop := {
  trace_enter : blocks !! "#2" = Some (
    Val tr <-{ PtrOp } (Val rt at{struct_runtime} "ref_tracer") ;
    if{IntOp i32, None}: (use{PtrOp} ((!{PtrOp} (Val tr)) at{struct__reftracer_runtime_state}
      "tracer_func")) !={PtrOp, PtrOp, i32} (NULL)
    then Goto "#4" else Goto "#5")%E;
  trace_invoke : blocks !! "#4" = Some (
    Val d <-{ PtrOp }
      use{PtrOp} ((!{PtrOp} (Val tr)) at{struct__reftracer_runtime_state} "tracer_data") ;
    expr: (Call (use{PtrOp} ((!{PtrOp} (Val tr)) at{struct__reftracer_runtime_state}
       "tracer_func")) [@{expr} use{PtrOp} (Val a) ;
       UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v (bool_to_Z destroy) i32) ;
       use{PtrOp} (Val d) ]) ;
    Goto "#1")%E;
  trace_skip : blocks !! "#5" = Some (Goto "#1");
  trace_exit : blocks !! "#1" = Some (
    if{IntOp i32, None}: i2v 0 i32 then Goto "#2" else Goto "#3")%E
}.

Definition tracer_call (fn : addr) (p : loc) destroy (data : loc) :=
  Call (Val (fn_loc fn)) [Val p; Val (i2v (bool_to_Z destroy) u32); Val data].

Section Trace.
  Context `{!refinedcG Σ}.
  Implicit Types (hook : option (addr * loc)).

  Definition tracer_field rt name val :=
    ptr_field (tracer_address rt) struct__reftracer_runtime_state name val.

  Definition tracer_state rt hook :=
    match hook with
    | None => tracer_disabled rt
    | Some (fn, data) => loc_in_bounds rt (ly_size struct_runtime) ∗
        tracer_field rt "tracer_func" (fn_loc fn) ∗ tracer_field rt "tracer_data" data
    end%I.

  (* An enabled callback receives the event and context. Its postcondition
     may describe a different tracer or other reentrant effects. *)
  Definition tracer_visit hook p destroy (Q : iProp Σ) :=
    match hook with
    | None => Q
    | Some (fn, data) => WP tracer_call fn p destroy data {{ _, Q }}
    end%I.
End Trace.
