From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  Participants CallExecution.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionExact ExpressionFrame
  FrameSteps Flow FlowCheck FlowBody FlowControl FlowRuns FlowPath ParticipantSum
  TailService DescriptorLower GetterProgram SavedGlobalModel GetterHeap GetterPath ArgumentPath OperandProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The final call sees both evaluated arguments and the last world.
   The first result is part of the continuation of the entire second
   operand, including the inner invocation. *)
Definition sample_operation {V} (calls : positional V nat nat) pick x use :=
  chain (calls 3 [x;6]) (λ left,
    chain (chain (calls 3 [x;6]) (λ value, calls use [value])) (λ right,
      calls pick [left;right])).

Section Paths.
  Context {V A B : Type}.
  Variable choose : nat -> list nat -> V -> destination (operand_frame + unit) callback.
  Variable api : expression_runtime V nat.
  Variable plan : V -> unit -> list nat -> tail_decision nat nat.
  Variable native : participant V nat nat (option callback) A B.
  Local Notation frames := (flow_participant api no_bits operand_bodies).
  Local Notation service := (tail_service plan).
  Local Notation host := (participant_sum frames service).
  Local Notation code := (left_member frames service).
  Local Notation m := (stack_semantics (mixed choose host native)).
  Local Notation calls := (call m).
  Local Notation actual := (replace_calls api calls).

  Lemma operand_routed key f xs w op u :
    choose f xs w = PythonFrame (inl key) ->
    length xs = operand_arity key ->
    flow_path actual (Flow.table (operand_bodies key)) Possible no_bits
      (body_locals (Flow.header (operand_bodies key)) xs) (Flow.entry (operand_bodies key)) w op u ->
    ∀ r t, calls f xs w r t <-> op u r t.
  Proof.
    intros Hsel Hlen Hpath r t.
    rewrite (call_selected m _ _ _ _ Hsel)
      (executed_flow_member api no_bits operand_bodies host code choose native key).
    eapply path_execution; last exact Hpath.
    exists (operand_code key). have Hcheck := operand_checked key.
    rewrite -Hlen object_flow_iff in Hcheck. exact (proj1 Hcheck).
  Qed.

  Theorem sample_path pick x use w :
    choose 10 [pick;x;use] w = PythonFrame (inl Sample) ->
    ∀ r t, calls 10 [pick;x;use] w r t <-> sample_operation calls pick x use w r t.
  Proof.
    intros H. apply (operand_routed Sample _ _ _ _ _ H eq_refl).
    apply finish_path.
    eapply arguments_call_path with (f:=pick) (mid:=w) (args:=[calls 3 [x;6];
      chain (calls 3 [x;6]) (λ v, calls use [v])]); [by apply exact_local| |done].
    constructor; first by intros u; apply read_path.
    constructor; last constructor. intros u.
    eapply arguments_call_path with (f:=use) (mid:=u) (args:=[calls 3 [x;6]]);
      [by apply exact_local| |done].
    constructor; [intros; by apply read_path|constructor].
  Qed.

  Lemma pick_path x y w first :
    choose 22 [x;y] w = PythonFrame (inl (Pick first)) ->
    effect_at (calls 22 [x;y]) w (Returned (if first then x else y)) w.
  Proof.
    intros H r t. apply (operand_routed (Pick first) _ _ _ (succeed (if first then x else y))
      w H eq_refl).
    apply finish_path. intros k fail. rewrite observe_success.
    destruct first; [apply (observe_success Possible (ObjectValue x) w k fail)|
      apply (observe_success Possible (ObjectValue y) w k fail)].
  Qed.

  Lemma operand_getter_path d x c w reply u :
    choose 4 [d;x;c] w = PythonFrame (inl ReadThrough) ->
    effect_at (resolve_global api 12) w reply u ->
    ∀ r t, calls 4 [d;x;c] w r t <->
      match reply with
      | Returned f => calls f [d] u r t
      | Raised e => r = Raised e ∧ t = u
      end.
  Proof.
    intros H Hread. destruct reply as [f|e].
    - apply (operand_routed ReadThrough _ _ _ (calls f [d]) u H eq_refl).
      apply finish_path, (invoke_path actual _ _ _ _ _ _ f u [d]).
      + eapply exact_global with (name:=12) (key:=target_key) (out:=Returned f); done.
      + eapply exact_cons; [by apply exact_local|apply exact_no_args].
    - apply (operand_routed ReadThrough _ _ _ (λ v r t, r = Raised e ∧ t = v) u H eq_refl).
      apply raise_path. eapply callee_error.
      eapply exact_global with (name:=12) (key:=target_key) (out:=Raised e); done.
  Qed.
End Paths.
