From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame ExpressionExact
  FrameExact FrameControl FrameSteps FrameMember ParticipantSum MemberInvocation MemberPath
  FlowPath ArgumentPath SavedGlobalModel GetterHeap DoubleRead.

Import Reads.

(* These paths describe real requests without fixing the implementation
   of the getter, the lookup service, the picker, or native callbacks.
   Each success threads the full state into the next request. *)
Definition read_requests {W} (invoke : nat -> list nat -> effect W nat nat) picker read x :=
  chain (invoke read [x;6]) (λ a, chain (invoke read [x;6]) (λ b, invoke picker [a;b])).

Section Paths.
  Context {W L A B Native C K : Type}.
  Variable first : bool.
  Variable api : expression_runtime W nat.
  Variable host : participant W nat nat L A B.
  Local Notation body := (bodies first).
  Variable member : participant_embedding (frame_participant api body) host.
  Variable choose : nat -> list nat -> W -> destination L Native.
  Variable native : participant W nat nat (option Native) C K.
  Local Notation p := (mixed choose host native).
  Local Notation m := (stack_semantics p).
  Local Notation invoke := (call m).
  Local Notation effective := (replace_calls api invoke).

  Lemma picker_path a b w :
    choose 22 [a;b] w = PythonFrame (member_label member Pick) ->
    effect_at (invoke 22 [a;b]) w (Returned (if first then a else b)) w.
  Proof.
    intros Hsel r t. rewrite (call_selected m _ _ _ _ Hsel)
      (executed_frame_member api body host member choose native Pick).
    apply exact_frame; first by exists (lowered first Pick); apply checked.
    destruct first; by apply exact_local.
  Qed.

  Lemma reader_getter_path d x c w fn u :
    choose 4 [d;x;c] w = PythonFrame (member_label member Getter) ->
    effect_at (resolve_global api 12) w fn u ->
    ∀ out t, invoke 4 [d;x;c] w out t <->
      match fn with
      | Raised e => out = Raised e ∧ t = u
      | Returned f => invoke f [d] u out t
      end.
  Proof.
    intros Hsel Hglobal.
    eapply (member_tail_call api body host member choose native Getter 4 [d;x;c] w
      (Expr.Global 0) [Expr.Local "descriptor"]%string fn u (Returned [d]) u Hsel).
    - exists (lowered first Getter). by apply checked.
    - done.
    - eapply exact_global with (name := 12) (key := target_key); [done|exact Hglobal].
    - intros. eapply exact_cons; [by apply exact_local|apply exact_no_args].
  Qed.

  Lemma reader_operand_path picker read x mode w :
    expression_path effective table mode
      (body_locals (body Both) [picker;read;x]) access w (invoke read [x;6]) w.
  Proof.
    eapply invoke_path with (fn := read) (xs := [x;6]) (mid := w); first by apply exact_local.
    eapply exact_cons; first by apply exact_local.
    eapply exact_cons; last apply exact_no_args.
    by eapply exact_literal with (key := read_key).
  Qed.

  Theorem two_read_path picker read x w :
    choose 24 [picker;read;x] w = PythonFrame (member_label member Both) ->
    ∀ r t, invoke 24 [picker;read;x] w r t <-> read_requests invoke picker read x w r t.
  Proof.
    intros Hsel. apply (member_path_execution api body host member choose native
      Both 24 [picker;read;x] expression _ _ _ Hsel).
    - exists (lowered first Both). by apply checked.
    - done.
    - apply (arguments_call_path effective table Possible
        (body_locals (body Both) [picker;read;x]) (Expr.Local "pick"%string)
        [access;access] [invoke read [x;6];invoke read [x;6]] picker w w).
      + by apply exact_local.
      + constructor; first apply reader_operand_path.
        constructor; [apply reader_operand_path|done].
      + discriminate.
  Qed.
End Paths.
