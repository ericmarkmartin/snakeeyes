From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionOwnership
  ExpressionBoundary ExpressionFrame FrameControl FrameSteps FrameBody FrameProjection FrameLift
  SortCheck SortServices SortTyping SortProjection.

Section Lift.
  Context {W V : Type} `{Countable Id, !objectsG Σ Id}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Variable private : V -> option Id -> iProp Σ.
  Hypothesis Hprivate : ∀ v t e, valid v -> valid t -> steady v t ->
    private v None ==∗ private t e.

  Variable high : expression_runtime W Id.
  Variable low : expression_runtime V Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation graph := (λ v, heap (view v)).
  Local Notation extension := (extended_policy view policy private).

  (* The same proof works for standalone evaluation and for a frame
     suspended on the shared stack. Only a service site opens the
     private resource. Intermediate worlds come from the binding. *)
  Theorem project_services calls stack code v :
    valid v ->
    projects_code view valid steady high low table inputs calls stack code v ->
    services high table inputs γ heap policy calls stack code (view v) ->
    services low table inputs γ graph extension calls stack code v.
  Proof.
    induction code as [|op rest IH] in stack,v |- *; first done.
    intros Hv [Hsite Htail] [Hsupport Hnext]. split.
    - intros Hneed. rewrite /site_projects Hneed in Hsite.
      iApply (lift_support view valid steady γ heap policy private Hprivate _ _ _ _ Hv Hsite).
      by iApply Hsupport.
    - intros y t Hr. destruct (site_step _ _ _ _ _ _ _ _ _ _ _ _ _ Hsite Hv Hr)
        as [Hpublic Hvalid].
      apply IH; [done|by apply Htail|by apply Hnext].
  Qed.
End Lift.

Section Frame.
  Context `{EqDecision Name} {W V Frame Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : expression_runtime W Id.
  Variable base : expression_runtime V Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable choose : Id -> list Id -> V -> destination Frame Native.
  Variable native : participant V Id Id (option Native) C K.
  Local Notation m := (stack_semantics (mixed choose (frame_participant base bodies) native)).
  Local Notation actual := (replace_calls base (call m)).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable private : V -> option Id -> iProp Σ.
  Local Notation graph := (λ v, heap (view v)).
  Local Notation resources := (λ v e, (extra (view v) e ∗ private v e)%I).

  Theorem analyzed_extension key f xs v code :
    (∀ v t e, valid v -> valid t -> steady v t -> private v None ==∗ private t e) ->
    valid v ->
    analyze_frame (bodies key) (length xs) = Some code ->
    Forall (live (graph v)) (body_roots (bodies key)) ->
    projects_code view valid steady high actual (body_pool (bodies key)) (body_inputs xs)
      SharedCalls [] code v ->
    services high (body_pool (bodies key)) (body_inputs xs) γ heap (private_roots extra)
      SharedCalls [] code (view v) ->
    stack_frame_ready actual bodies m γ graph resources key f xs v.
  Proof.
    intros Hprivate Hv Hcheck Hlive Hcode Hservices.
    apply (analyzed_on_stack base bodies choose native γ graph resources key f xs v code);
      [done|done|].
    exact (project_services view valid steady γ heap (private_roots extra) private Hprivate
      high actual _ _ SharedCalls _ _ _ Hv Hcode Hservices).
  Qed.
End Frame.
