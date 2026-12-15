From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ListResizeCheck ListGrowth ListResizeFrame.

Local Open Scope Z_scope.

Definition adjusted_capacity target cap :=
  if keeps_storage cap target then cap else grown_slots target.

Section Target.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (K : loc -> iProp Σ).

  Definition target_request e base target cap R K :=
    if keeps_storage cap target then K base else resize_request e base (grown_slots target) R K.

  Definition resize_adjustment p base n target cap after R K v : iProp Σ :=
    ((⌜v = i2v (-1) i32⌝ ∗ list_header p base n cap ∗ R) ∨
     (⌜v = i2v 0 i32⌝ ∗ ∃ fresh, list_header p fresh target after ∗ K fresh))%I.
End Target.
