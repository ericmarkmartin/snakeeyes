From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Interop
  CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression FrameSteps ParticipantSum MemberRuns
  TailService DescriptorPlan DescriptorLower Flow FlowControl FlowRuns FlowBody DescriptorFlow.

Section Access.
  Context `{EqDecision Name} {W L Frame Native A B C K : Type} `{Countable Id}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable bodies : L -> Flow.routine Name Id.
  Variable host : participant W Id Id Frame A B.
  Variable code : participant_embedding (flow_participant api boolean bodies) host.
  Variable model : attribute_model W Id Id Id.
  Variable invalid missing : Id.
  Local Notation plan := (descriptor_plan model invalid missing).
  Variable read : participant_embedding (tail_service plan) host.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose host native).
  Local Notation m := (stack_semantics p).
  Local Notation effective := (replace_calls api (call m)).
  Local Notation attrs := (descriptor_runtime model invalid missing (call m)).
  Local Notation source := (with_lookup effective (generic_get attrs)).

  (* This is a correspondence for a selected frame in a linked machine.
     Getter bodies can reenter the same frame. Only completed invocations
     are characterized here. Safety uses the open participant contracts. *)
  Theorem descriptor_runs key service slot body f xs w out t :
    bodies key = lower_access slot body ->
    constants (Flow.table body) !! slot = Some service ->
    (∀ x n v, choose service [x;n] v = PythonFrame (member_label read tt)) ->
    choose f xs w = PythonFrame (member_label code key) ->
    call m f xs w out t <-> flow_execution body source boolean xs w out t.
  Proof.
    intros Hbody Hslot Hread Hsel.
    rewrite (call_selected m _ _ _ _ Hsel)
      (executed_flow_member api boolean bodies host code choose native key) Hbody.
    apply (access_execution effective boolean (generic_get attrs) slot service); last done.
    intros x n v r u.
    apply (descriptor_entry model invalid missing p
      (nested_member read (python_member choose host native)) service x n v r u).
    apply Hread.
  Qed.
End Access.
