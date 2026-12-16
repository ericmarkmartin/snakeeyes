From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ReserveCells ReferenceTrace ReferenceTrack
  BytesNewFrame BytesReallocFrame BytesReallocGuard.

Local Open Scope string_scope.

Definition br_labels := TraceLabels "#7" "#12" "#13" "#6" "#8".

Lemma br_trace_site e s :
  trace_site_at br_labels (bn_runtime (br_new e)) (br_v s) (br_trace s) (br_data s)
    true (br_blocks e s).
Proof. by constructor. Qed.

Section Trace.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* The destroy event precedes the allocator and receives the original
     address. It can change the tracer before the later create event. *)
  Lemma wps_br_trace e s pv n p old hook (Q : iProp Σ) Φ :
    br_saved s pv n p old -∗ tracer_state (bn_runtime (br_new e)) hook -∗
    (tracer_state (bn_runtime (br_new e)) hook -∗ tracer_visit hook p true Q) -∗
    (br_saved s pv n p old -∗ Q -∗ WPs Goto "#8" {{ br_blocks e s, br_post s Φ }}) -∗
    WPs Goto "#20" {{ br_blocks e s, br_post s Φ }}.
  Proof.
    iIntros "(Hab & Hv & Ho & Htr & Hd & Hsv) Hstate Hvisit Hnext".
    br_jump. br_jump.
    iApply (wps_reftracer_track_at _ _ _ _ _ _ _ _ _ Q _ (br_trace_site e s)
      with "Hv Htr Hd Hstate Hvisit").
    iIntros "Hv Htr Hd HQ".
    by iApply ("Hnext" with "[$Hab $Hv $Ho $Htr $Hd $Hsv] HQ").
  Qed.
End Trace.
