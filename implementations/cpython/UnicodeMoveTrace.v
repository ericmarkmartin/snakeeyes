From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import TwoArgs.
From SnakeEyes.CPython Require Import ReserveCells ReferenceTrace ReferenceTrack
  UnicodeMoveFrame UnicodeMoveGuard.

Local Open Scope string_scope.

Definition um_labels := TraceLabels "#6" "#11" "#12" "#5" "#7".

Lemma um_trace_site e s :
  trace_site_at um_labels (um_runtime e) (um_p s) (um_trace s) (um_hook_data s)
    true (um_blocks e s).
Proof. by constructor. Qed.

Section Trace.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* The event names the original address. Its continuation may
     supply a different tracer for _Py_NewReferenceNoTotal. *)
  Lemma wps_um_trace e s p n size hook (Q : iProp Σ) Φ :
    um_sized s p n size -∗ tracer_state (um_runtime e) hook -∗
    (tracer_state (um_runtime e) hook -∗ tracer_visit hook p true Q) -∗
    (um_sized s p n size -∗ Q -∗ WPs Goto "#7" {{ um_blocks e s, um_post s Φ }}) -∗
    WPs Goto "#4" {{ um_blocks e s, um_post s Φ }}.
  Proof.
    iIntros "([Hp Hn] & (Ht & Hd & Hc & Hr) & Hsz) Hstate Hvisit Hnext".
    indexed_jump.
    iApply (wps_reftracer_track_at _ _ _ _ _ _ _ _ _ Q _ (um_trace_site e s)
      with "Hp Ht Hd Hstate Hvisit").
    iIntros "Hp Ht Hd HQ".
    by iApply ("Hnext" with "[$Hp $Hn $Ht $Hd $Hc $Hr $Hsz] HQ").
  Qed.
End Trace.
