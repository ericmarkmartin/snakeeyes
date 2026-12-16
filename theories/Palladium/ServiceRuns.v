From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl
  StackWP FutureProgram ServiceUse ServiceStack.

Section Link.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable allow : service_use Id -> bool.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Hypothesis Hregistry : registry_installed allow choose bodies.
  Local Notation program api := (mixed choose (frame_participant api bodies) native).
  Local Notation lang api := (stack_language (program api)).
  Local Notation entry f xs := (Dispatching f xs []).

  Variable api : expression_runtime W Id.
  Local Notation small := (restrict_runtime allow api).

  (* All finite prefixes agree, including during a callback, on the
     exact control, stacks, pending indicator and intermediate world. *)
  Theorem restricted_steps f xs w n κ ρ :
    nsteps (Λ:=lang small) n ([entry f xs],(w,None)) κ ρ <->
    nsteps (Λ:=lang api) n ([entry f xs],(w,None)) κ ρ.
  Proof.
    symmetry. apply path_steps. by apply planned_paths.
  Qed.

  Corollary restricted_calls f xs w out after :
    call (stack_semantics (program small)) f xs w out after <->
    call (stack_semantics (program api)) f xs w out after.
  Proof.
    symmetry. apply path_calls. by apply planned_paths.
  Qed.

  (* This preserves safety in both directions. It cannot turn a
     program whose original action may block into a safe one. *)
  Theorem restricted_adequacy f xs w post :
    adequate (Λ:=lang small) NotStuck (entry f xs) (w,None) post <->
    adequate (Λ:=lang api) NotStuck (entry f xs) (w,None) post.
  Proof.
    symmetry. apply path_adequacy. by apply planned_paths.
  Qed.
End Link.
