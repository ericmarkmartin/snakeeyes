From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame ExpressionExact
  FrameExact FrameControl FrameSteps FrameMember ParticipantSum MemberInvocation MemberPath
  FlowPath ArgumentPath SavedGlobalModel GetterHeap DoubleRead EagerProgram.

Import Eager.

(* Keep the maker effect and the lookup effects separate. The
   outer request is reachable only after the maker returns. *)
Definition eager_action {W} (invoke : positional W nat nat) read x n make :=
  chain (invoke make [x;6]) (λ d, invoke read [x;n;d]).

Section Paths.
  Context {W L A B Native C K : Type}.
  Variable api : expression_runtime W nat.
  Variable host : participant W nat nat L A B.
  Variable member : participant_embedding (frame_participant api bodies) host.
  Variable choose : nat -> list nat -> W -> destination L Native.
  Variable native : participant W nat nat (option Native) C K.
  Local Notation p := (mixed choose host native).
  Local Notation m := (stack_semantics p).
  Local Notation invoke := (call m).
  Local Notation effective := (replace_calls api invoke).

  Lemma eager_pick a b w :
    choose 22 [a;b] w = PythonFrame (member_label member Reads.Pick) ->
    effect_at (invoke 22 [a;b]) w (Returned a) w.
  Proof.
    intros Hsel r t. rewrite (call_selected m _ _ _ _ Hsel)
      (executed_frame_member api bodies host member choose native Reads.Pick).
    apply exact_frame; first by exists (lowered Reads.Pick); apply checked.
    by apply exact_local.
  Qed.

  Lemma eager_getter d x c w fn u :
    choose 4 [d;x;c] w = PythonFrame (member_label member Reads.Getter) ->
    effect_at (resolve_global api 12) w fn u ->
    ∀ out t, invoke 4 [d;x;c] w out t <->
      match fn with
      | Raised e => out = Raised e ∧ t = u
      | Returned f => invoke f [d] u out t
      end.
  Proof.
    intros Hsel Hglobal.
    eapply (member_tail_call api bodies host member choose native Reads.Getter 4 [d;x;c] w
      (Expr.Global 0) [Expr.Local "descriptor"]%string fn u (Returned [d]) u Hsel).
    - exists (lowered Reads.Getter). by apply checked.
    - done.
    - eapply exact_global with (name := 12) (key := target_key); [done|exact Hglobal].
    - intros. eapply exact_cons; [by apply exact_local|apply exact_no_args].
  Qed.

  Lemma eager_operand (locals : list (string * datum nat)) term w x :
    expression_at effective Reads.table locals term w (Returned (ObjectValue x)) w ->
    expression_path effective Reads.table Possible locals term w (succeed x) w.
  Proof. intros H k fail. by rewrite H observe_success. Qed.

  Lemma eager_arguments read x n make :
    operand_paths effective Reads.table Possible
      (body_locals (bodies Reads.Both) [read;x;n;make])
      [Expr.Local "x";Expr.Local "key";compute]%string
      [succeed x;succeed n;invoke make [x;6]].
  Proof.
    constructor; first by intros w; apply eager_operand, exact_local.
    constructor; first by intros w; apply eager_operand, exact_local.
    constructor; last done. intros w.
    eapply invoke_path with (fn := make) (xs := [x;6]) (mid := w); first by apply exact_local.
    eapply exact_cons; first by apply exact_local. eapply exact_cons; last apply exact_no_args.
    by eapply exact_literal with (key := read_key).
  Qed.

  Theorem eager_requests read x n make w :
    choose 24 [read;x;n;make] w = PythonFrame (member_label member Reads.Both) ->
    ∀ r t, invoke 24 [read;x;n;make] w r t <-> eager_action invoke read x n make w r t.
  Proof.
    intros Hsel r t.
    have Harg := arguments_call_path effective Reads.table Possible
      (body_locals (bodies Reads.Both) [read;x;n;make]) (Expr.Local "read"%string) _ _ read w w ltac:(by apply exact_local)
      (eager_arguments read x n make) ltac:(discriminate).
    rewrite (member_path_execution api bodies host member choose native Reads.Both 24
      [read;x;n;make] expression w _ w Hsel (ex_intro _ (lowered Reads.Both)
        (checked Reads.Both [read;x;n;make] eq_refl)) eq_refl Harg).
    cbn [ordered_arguments].
    have Hlocal (a : nat) : effect_at (succeed (E:=nat) a) w (Returned a) w
      by intros.
    by rewrite (chain_at _ _ _ _ _ (Hlocal x)) (chain_at _ _ _ _ _ (Hlocal n)).
  Qed.
End Paths.
