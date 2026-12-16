From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack Participants
  CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl FrameSteps
  FrameBody FrameResults LocalFrame Segment ParticipantSum MemberRuns.

Section Member.
  Context `{EqDecision Name} {W Id Frame L A B : Type}.
  Variable api : expression_runtime W Id.
  Variable bodies : L -> expression_body Name Id.
  Variable host : participant W Id Id Frame A B.
  Variable member : participant_embedding (frame_participant api bodies) host.

  Definition member_segment : segment api host.
  Proof.
    refine {| embed_code := member_code member; embed_save := member_slot member |}.
    - intros. apply (member_step member).
    - intros. apply (member_resume member).
  Defined.

  Context {Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose host native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls api (call m)).
  Local Notation label key := (PythonFrame (member_label member key)).

  Lemma executed_frame_member key f xs w r u :
    enter m (label key) f xs w r u <->
      frame_execution (bodies key) actual xs w r u.
  Proof.
    pose embedded := nested_member member (python_member choose host native).
    rewrite -(local_frame api bodies (call m) key f). apply (executed_member p embedded).
  Qed.

  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.

  (* A host may assign labels to other participants as well. Its
     frame table only needs to supply this one registered body. *)
  Theorem member_from_source key f xs w :
    source_ready actual γ heap extra (bodies key) xs w ->
    stack_frame_ready actual (λ _, bodies key) m γ heap extra (member_label member key) f xs w.
  Proof.
    intros Hready. apply frame_from_expression; first done.
    intros. by apply executed_frame_member.
  Qed.
End Member.
