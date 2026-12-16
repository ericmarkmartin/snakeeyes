From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl FrameSteps
  FrameBody FutureProof ServiceUse ServiceStack.

Section Readiness.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable allow : service_use Id -> bool.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Variable api : expression_runtime W Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation small := (restrict_runtime allow api).
  Local Notation m base := (stack_semantics (mixed choose (frame_participant base bodies) native)).
  Local Notation effective base := (replace_calls base (call (m base))).
  Local Notation ready base := (stack_frame_ready (effective base) bodies (m base) γ heap extra).

  Theorem restricted_ready key f xs w :
    registry_installed allow choose bodies -> choose f xs w = PythonFrame key ->
    (ready small key f xs w <-> ready api key f xs w).
  Proof.
    intros Hregistry Hselect. symmetry.
    by apply (path_ready choose bodies native api small
      (planned_paths allow choose bodies native api Hregistry)).
  Qed.
End Readiness.
