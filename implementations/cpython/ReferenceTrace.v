From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields GCNewCode GCReference.

Local Open Scope string_scope.

(* Each _PyReftracerTrack expansion has the same four basic blocks.
   Their labels and the continuation after the do/while loop depend
   on the surrounding function. *)
Record trace_labels := TraceLabels {
  trace_begin : label; trace_hook : label; trace_none : label;
  trace_loop : label; trace_after : label
}.

Record trace_site_at (labels : trace_labels) (rt a tr d : loc) (destroy : bool) (blocks : gmap label stmt) : Prop := {
  trace_enter_at : blocks !! trace_begin labels = Some (
    Val tr <-{ PtrOp } (Val rt at{struct_runtime} "ref_tracer") ;
    if{IntOp i32, None}: (use{PtrOp} ((!{PtrOp} (Val tr)) at{struct__reftracer_runtime_state}
      "tracer_func")) !={PtrOp, PtrOp, i32} (NULL)
    then Goto (trace_hook labels) else Goto (trace_none labels))%E;
  trace_invoke_at : blocks !! trace_hook labels = Some (
    Val d <-{ PtrOp }
      use{PtrOp} ((!{PtrOp} (Val tr)) at{struct__reftracer_runtime_state} "tracer_data") ;
    expr: (Call (use{PtrOp} ((!{PtrOp} (Val tr)) at{struct__reftracer_runtime_state}
       "tracer_func")) [@{expr} use{PtrOp} (Val a) ;
       UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v (bool_to_Z destroy) i32) ;
       use{PtrOp} (Val d) ]) ;
    Goto (trace_loop labels))%E;
  trace_skip_at : blocks !! trace_none labels = Some (Goto (trace_loop labels));
  trace_exit_at : blocks !! trace_loop labels = Some (
    if{IntOp i32, None}: i2v 0 i32 then Goto (trace_begin labels) else Goto (trace_after labels))%E
}.

(* Labels used in both new_reference and _Py_Dealloc. *)
Definition reference_labels := TraceLabels "#2" "#4" "#5" "#1" "#3".
Definition trace_site := trace_site_at reference_labels.
Definition Build_trace_site := Build_trace_site_at reference_labels.
Definition trace_enter := trace_enter_at reference_labels.
Definition trace_invoke := trace_invoke_at reference_labels.
Definition trace_exit := trace_exit_at reference_labels.
Definition trace_skip := trace_skip_at reference_labels.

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
