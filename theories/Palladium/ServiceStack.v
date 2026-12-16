From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl
  FutureProgram ServiceUse ServiceFrame.

Section Stack.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable allow : service_use Id -> bool.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Definition registry_installed :=
    ∀ key f xs w, choose f xs w = PythonFrame key ->
      installed_body allow (bodies key) xs = true.

  (* A list of known service inputs can be checked without first
     choosing a particular Python runtime or native participant. *)
  Lemma planned_paths api :
    registry_installed ->
    path_registry choose bodies native api (restrict_runtime allow api).
  Proof.
    intros H key f xs w Hsel.
    destruct (proj1 (installed_iff _ _ _) (H key f xs w Hsel)) as (code & Hcheck & Hservices).
    exists code. split; first done. by apply serviced_path.
  Qed.
End Stack.
