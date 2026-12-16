From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  Participants CallExecution.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionExact ExpressionFrame
  FrameSteps Flow FlowCheck FlowBody FlowControl FlowRuns FlowPath ParticipantSum
  TailService DescriptorLower GetterProgram SavedGlobalModel GetterHeap.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Let a nested call choose its own final world. A native binding can
   change private memory without changing the frame path. *)
Section Paths.
  Context {V A B L C K : Type}.
  Variable choose : nat -> list nat -> V -> destination L callback.
  Variable api : expression_runtime V nat.
  Variable host : participant V nat nat L C K.
  Variable code : participant_embedding (flow_participant api no_bits access_bodies) host.
  Variable native : participant V nat nat (option callback) A B.
  Local Notation m := (stack_semantics (mixed choose host native)).
  Local Notation calls := (call m).
  Local Notation actual := (replace_calls api calls).

  Lemma access_member key xs w op u :
    choose (access_function key) xs w = PythonFrame (member_label code key) ->
    length xs = access_arity key ->
    flow_path actual (Flow.table (access_bodies key)) Possible no_bits
      (body_locals (Flow.header (access_bodies key)) xs) (Flow.entry (access_bodies key)) w op u ->
    ∀ r t, calls (access_function key) xs w r t <-> op u r t.
  Proof.
    intros Hsel Hlen Hpath r t.
    rewrite (call_selected m _ _ _ _ Hsel)
      (executed_flow_member api no_bits access_bodies host code choose native key).
    eapply path_execution; last exact Hpath.
    exists (access_code key). have Hcheck := checked_access key.
    rewrite -Hlen object_flow_iff in Hcheck. exact (proj1 Hcheck).
  Qed.

  Lemma read_path locals x w :
    fetch "obj" locals = Some (ObjectValue x) ->
    expression_path actual (Pools [3] read_names) Possible locals (lower_getattr 0 access_expr)
      w (calls 3 [x;6]) w.
  Proof.
    intros Hx. apply (invoke_path actual _ _ _ _ _ _ 3 w [x;6]); first by apply exact_constant.
    eapply exact_cons; first by apply exact_local.
    eapply exact_cons; [by apply (exact_literal _ _ _ _ _ read_key)|apply exact_no_args].
  Qed.

  Lemma read_through x w :
    choose 10 [x] w = PythonFrame (member_label code ReadLiteral) ->
    ∀ r t, calls 10 [x] w r t <-> calls 3 [x;6] w r t.
  Proof.
    intros H. apply (access_member ReadLiteral _ _ (calls 3 [x;6]) w H eq_refl).
    by apply finish_path, read_path.
  Qed.

  Lemma variable_through x name w :
    choose 22 [x;name] w = PythonFrame (member_label code ReadVariable) ->
    ∀ r t, calls 22 [x;name] w r t <-> calls 3 [x;name] w r t.
  Proof.
    intros H. apply (access_member ReadVariable _ _ (calls 3 [x;name]) w H eq_refl).
    apply finish_path, (invoke_path actual _ _ _ _ _ _ 3 w [x;name]); first by apply exact_constant.
    eapply exact_cons; first by apply exact_local.
    eapply exact_cons; [by apply exact_local|apply exact_no_args].
  Qed.

  Theorem repeated_through x w :
    choose 24 [x] w = PythonFrame (member_label code ReadAgain) ->
    ∀ r t, calls 24 [x] w r t <-> chain (calls 3 [x;6]) (λ _, calls 3 [x;6]) w r t.
  Proof.
    intros H. apply (access_member ReadAgain _ _
      (chain (calls 3 [x;6]) (λ _, calls 3 [x;6])) w H eq_refl).
    apply save_path; [by apply read_path| |done].
    intros v t _. by apply finish_path, read_path.
  Qed.

  Lemma getter_through d x c w reply u :
    choose 4 [d;x;c] w = PythonFrame (member_label code GetField) ->
    effect_at (resolve_global api 12) w reply u ->
    ∀ r t, calls 4 [d;x;c] w r t <->
      match reply with
      | Returned f => calls f [d] u r t
      | Raised e => r = Raised e ∧ t = u
      end.
  Proof.
    intros H Hread. destruct reply as [f|e].
    - apply (access_member GetField _ _ (calls f [d]) u H eq_refl).
      apply finish_path, (invoke_path actual _ _ _ _ _ _ f u [d]).
      + eapply exact_global with (name:=12) (key:=target_key) (out:=Returned f); done.
      + eapply exact_cons; [by apply exact_local|apply exact_no_args].
    - apply (access_member GetField _ _ (λ v r t, r = Raised e ∧ t = v) u H eq_refl).
      apply raise_path. eapply callee_error.
      eapply exact_global with (name:=12) (key:=target_key) (out:=Raised e); done.
  Qed.
End Paths.

(* The original two-part host is one instance of these path rules. *)
Section Direct.
  Context {V A B : Type}.
  Variable choose : nat -> list nat -> V -> destination (access_frame + unit) callback.
  Variable api : expression_runtime V nat.
  Variable plan : V -> unit -> list nat -> tail_decision nat nat.
  Variable native : participant V nat nat (option callback) A B.
  Local Notation frames := (flow_participant api no_bits access_bodies).
  Local Notation service := (tail_service plan).
  Local Notation host := (participant_sum frames service).
  Local Notation code := (left_member frames service).
  Definition access_invoked := access_member choose api host code native.
  Definition read_invoked := read_through choose api host code native.
  Definition variable_invoked := variable_through choose api host code native.
  Definition repeated_invoked := repeated_through choose api host code native.
  Definition getter_invoked := getter_through choose api host code native.
End Direct.
