From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CodeNames.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  FrameControl FrameOperands FrameProjection SortServices.

(* A binding may implement only part of the abstract runtime.
   Compare actions on the operands actually reached. At a shared
   call there is no obligation to produce a terminating outcome. *)
Section Projection.
  Context {W V Id : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : expression_runtime W Id.
  Variable low : expression_runtime V Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation action api := (instruction_effect api table inputs).
  Implicit Types (op : instruction) (stack : list (datum Id)).

  Definition site_projects policy op stack :=
    if needs_service policy op then
      projects_operation view valid steady (action high op stack) (action low op stack)
    else ∀ v r t, valid v -> action low op stack v r t ->
      action high op stack (view v) r (view t) ∧ valid t.

  Lemma site_step policy op stack v r t :
    site_projects policy op stack ->
    valid v -> action low op stack v r t ->
    action high op stack (view v) r (view t) ∧ valid t.
  Proof.
    unfold site_projects. destruct (needs_service policy op); last by eauto.
    intros H Hv Hr. destruct (proj2 (H _ Hv) r t Hr) as (Ha & Ht & _). done.
  Qed.

  Lemma option_step (value : option (datum Id)) v r t :
    valid v -> option_effect (E:=Id) value v r t ->
    option_effect value (view v) r (view t) ∧ valid t.
  Proof. by destruct value; [intros Hv [-> ->]|]. Qed.

  Lemma load_projects policy op stack :
    needs_service AtomicCalls op = false -> site_projects policy op stack.
  Proof.
    intros H. destruct op; try done; intros v r t.
    - exact (option_step (inputs !! i) v r t).
    - exact (option_step (ObjectValue <$> constants table !! i) v r t).
    - exact (option_step (ObjectValue <$> name_ids (name_literals table) !! i) v r t).
    - by intros Hv [-> ->].
  Qed.

  Lemma request_projects n stack :
    projects_calls view valid (call_object high) (call_object low) ->
    site_projects SharedCalls (InvokeObject n) stack.
  Proof.
    intros H v r t Hv. rewrite !request_effect.
    destruct (decode_request n stack) as [[[f xs] rest]|]; last done.
    rewrite !lift_value_exact. intros (out & Hcall & ->).
    destruct (H _ _ _ _ _ Hcall Hv) as [Ha Ht].
    split; last done. by exists out.
  Qed.

  Fixpoint projects_code policy stack code v :=
    match code with
    | [] => True
    | op :: rest => site_projects policy op stack ∧
        ∀ y t, action low op stack v (Returned y) t ->
          projects_code policy (y :: drop (arity op) stack) rest t
    end.

  (* Covering every site syntactically is sufficient. The more
     precise rule above stops at an error and distinguishes two
     invocations of the same operation on different operands. *)
  Lemma code_covered policy stack code v :
    (∀ op, op ∈ service_sites policy code -> ∀ args,
      projects_operation view valid steady (action high op args) (action low op args)) ->
    (policy = SharedCalls -> (∃ n, InvokeObject n ∈ code) ->
      projects_calls view valid (call_object high) (call_object low)) ->
    projects_code policy stack code v.
  Proof.
    induction code as [|op rest IH] in stack,v |- *; first done.
    intros Hsvc Hcalls. cbn [service_sites] in Hsvc. split.
    - unfold site_projects. destruct (needs_service policy op) eqn:Hneed.
      + by apply Hsvc; left.
      + have H : site_projects policy op stack.
        { destruct op; try by apply load_projects.
          destruct policy; first done. apply request_projects. apply Hcalls; first done.
          eexists. by left. }
        by rewrite /site_projects Hneed in H.
    - intros y t Hr. apply IH.
      + intros op' Hin. apply Hsvc. destruct (needs_service policy op); last done. by right.
      + intros Hp [n Hin]. apply Hcalls; first done. exists n. by right.
  Qed.

  Corollary shared_covered stack code v :
    frame_projection view valid steady high low ->
    projects_code SharedCalls stack code v.
  Proof.
    intros H. apply code_covered; last by intros; apply (nested_projection _ _ _ _ _ H).
    intros op Hin args. apply (ordinary_projection _ _ _ _ _ H).
    induction code as [|i rest IH]; first by apply not_elem_of_nil in Hin.
    cbn [service_sites] in Hin. destruct (needs_service SharedCalls i) eqn:Hi;
      last by apply IH. apply elem_of_cons in Hin as [->|Hin]; [by destruct i|by apply IH].
  Qed.
End Projection.
