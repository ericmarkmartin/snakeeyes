From Stdlib Require Import ZArith Bool List.
From SnakeEyes.Runtime Require Import Result Effects Errors ExceptionFields SourceLine.
Import ListNotations.

Inductive stream := Stderr | ExceptHook | UnraisableHook.
Inductive last_field := LastExc | LastType | LastValue | LastTraceback.
Inductive announcement := MissingHook | FailedHook | OriginalException.
Inductive reason := Ordinary | BuildingArguments | LookingUpHook | FailedAudit | CallingHook.

Record report (O E : Type) := Report {
  kind : O;
  value : E;
  trace : O
}.
Arguments Report {O E} _ _ _.
Arguments kind {O E} _.
Arguments value {O E} _.
Arguments trace {O E} _.

Inductive call (O E : Type) :=
  | Except (data : report O E)
  | Unraisable (args : O).
Arguments Except {O E} _.
Arguments Unraisable {O E} _.

Inductive completion (E : Type) := Finished | Exited (e : E).
Arguments Finished {E}.
Arguments Exited {E} _.

Definition transition (W : Type) := W -> W -> Prop.
Definition keep {W} : transition W := fun w after => after = w.
Definition followed {W} (first second : transition W) : transition W :=
  fun w after => exists mid, first w mid /\ second mid after.

Record report_model (W O E : Type) := {
  fields : field_model W O E;
  same : forall x y : O, {x = y} + {x <> y};
  lookup : stream -> effect W (option O) E;
  release : O -> option E -> transition W;
  clear : E -> transition W;

  (* Display first tries traceback._print_exception_bltin. A false
     result denotes an unavailable helper without a pending exception. *)
  traceback_helper : E -> effect W bool E;
  recursive_display : O -> E -> effect W unit E;
  flush : O -> effect W unit E;
  dump : E -> option E -> transition W;

  (* Fetch and normalize, optionally synthesizing a traceback from
     the current frame. Custom normalization can itself raise. *)
  prepare : E -> W -> report O E -> W -> Prop;
  ordinary_normalization : W -> E -> Prop;
  make_args : report O E -> option O -> effect W O E;
  args_fields : W -> O -> option (list O);
  release_event : report O E -> option E -> transition W;
  default_unraisable : reason -> E -> option O -> transition W;

  (* An audit error from sys.excepthook uses the formatted
     unraisable path and can therefore invoke sys.unraisablehook. *)
  report_audit : E -> transition W;
  audit : option O -> call O E -> effect W unit E;
  invoke : O -> call O E -> effect W O E;
  set_last : last_field -> O -> effect W unit E;
  runtime_error : W -> E -> bool;
  inspect : W -> bool;
  system_exit : W -> E -> bool;
  exit_process : E -> transition W;
  announce : announcement -> transition W
}.
Arguments fields {W O E} _.
Arguments same {W O E} _.
Arguments lookup {W O E} _.
Arguments release {W O E} _.
Arguments clear {W O E} _.
Arguments traceback_helper {W O E} _.
Arguments recursive_display {W O E} _.
Arguments flush {W O E} _.
Arguments dump {W O E} _.
Arguments prepare {W O E} _.
Arguments ordinary_normalization {W O E} _.
Arguments make_args {W O E} _.
Arguments args_fields {W O E} _.
Arguments release_event {W O E} _.
Arguments default_unraisable {W O E} _.
Arguments report_audit {W O E} _.
Arguments audit {W O E} _.
Arguments invoke {W O E} _.
Arguments set_last {W O E} _.
Arguments runtime_error {W O E} _.
Arguments inspect {W O E} _.
Arguments system_exit {W O E} _.
Arguments exit_process {W O E} _.
Arguments announce {W O E} _.

Section Reporting.
  Context {W O E : Type}.
  Variable model : report_model W O E.
  Let fm := fields model.
  Let ev := view fm.
  Let none := none_object ev.
  Local Notation step := (transition W).

  Definition or_none (x : option O) := match x with None => none | Some o => o end.

  Definition ignore (action : effect W unit E) : step :=
    fun w after => exists out, quiet (clear model) action w out after.

  Definition drop_optional x err : step :=
    match x with Some obj => release model obj err | None => keep end.

  Definition fallback file e : step :=
    followed
      (fun w after =>
        recursive_display model file e w (Returned tt) after \/
        exists err mid ready,
          recursive_display model file e w (Raised err) mid /\
          clear model err mid ready /\ dump model e None ready after)
      (ignore (flush model file)).

  Definition render file e : step :=
    fun w after =>
      exists result mid, quiet (clear model) (traceback_helper model e) w result mid /\
        match result with
        | Some true => after = mid
        | _ => fallback file e mid after
        end.

  (* Only install the legacy traceback if it is valid, the exception
     has none and there is a live stderr stream to write to. *)
  Inductive attach (e : E) (tb : option O) (w : W) : W -> Prop :=
  | Existing old : traceback ev w e = Some old -> attach e tb w w
  | Absent : tb = None -> attach e tb w w
  | Invalid x : tb = Some x -> ~ is_trace fm w x -> attach e tb w w
  | Install x after : tb = Some x -> traceback ev w e = None -> is_trace fm w x ->
      set_trace fm e w tb (Returned tt) after -> attach e tb w after.

  Definition display e tb : step :=
    fun w after => exists result mid, lookup model Stderr w result mid /\
      match result with
      | Raised err => followed (dump model e (Some err)) (clear model err) mid after
      | Returned None => dump model e None mid after
      | Returned (Some file) =>
          if same model file none then release model file None mid after
          else followed (attach e tb)
                 (followed (render file e) (release model file None)) mid after
      end.

  Lemma silent_display e tb w after :
    (forall result mid, lookup model Stderr w result mid ->
      result = Returned (Some none) /\ mid = w) ->
    (forall ready, release model none None w ready -> ready = w) ->
    display e tb w after -> after = w.
  Proof.
    intros Hstderr Hdrop [result [mid [Hget H]]]. destruct (Hstderr _ _ Hget) as [-> ->].
    destruct (same model none none); [now apply Hdrop|contradiction].
  Qed.

  Definition argument_values data subject :=
    [kind data; instance ev (value data); trace data; none; or_none subject].

  Definition arguments data subject : effect W O E :=
    fun w out after => make_args model data subject w out after /\
      match out with
      | Returned args => args_fields model after args = Some (argument_values data subject)
      | Raised _ => True
      end.

  (* The default hook consumes the report it displays, including any
     secondary error. The original report is dropped first on failure. *)
  Definition failed data why secondary subject :=
    followed (release_event model data (Some secondary))
      (default_unraisable model why secondary subject).

  Definition builtin (data : report O E) args subject :=
    followed (release model args None)
      (default_unraisable model Ordinary (value data) subject).

  Definition call_hook data args subject hook : step :=
    if same model hook none then builtin data args subject else
    fun w after => exists out called dropped,
      invoke model hook (Unraisable args) w out called /\
      release model args (pending out) called dropped /\
      match out with
      | Returned x =>
          followed (release model x None) (release_event model data None) dropped after
      | Raised e => failed data CallingHook e (Some hook) dropped after
      end.

  Definition audited data args subject hook : step :=
    fun w after => exists checked mid,
      audit model (Some hook) (Unraisable args) w checked mid /\
      match checked with
      | Returned _ => call_hook data args subject hook mid after
      | Raised e =>
          followed (release model args (Some e)) (failed data FailedAudit e None) mid after
      end.

  Definition route data args subject : step :=
    fun w after => exists out mid, lookup model UnraisableHook w out mid /\
      match out with
      | Raised e =>
          followed (release model args (Some e)) (failed data LookingUpHook e None) mid after
      | Returned None => builtin data args subject mid after
      | Returned (Some hook) =>
          followed (audited data args subject hook) (release model hook None) mid after
      end.

  Definition unraisable original subject : step :=
    fun w after => exists data ready out mid,
      prepare model original w data ready /\
      (ordinary_normalization model w original -> value data = original) /\
      arguments data subject ready out mid /\
      match out with
      | Raised e => failed data BuildingArguments e subject mid after
      | Returned args => route data args subject mid after
      end.

  Definition snapshot w e := Report (class_of ev w e) e (or_none (traceback ev w e)).

  Definition publish data :=
    let obj := instance ev (value data) in
    followed (ignore (set_last model LastExc obj))
      (followed (ignore (set_last model LastType (kind data)))
        (followed (ignore (set_last model LastValue obj))
          (ignore (set_last model LastTraceback (trace data))))).

  Definition exits w e := negb (inspect model w) && system_exit model w e.

  Definition terminal e w (out : completion E) after :=
    out = Exited e /\ exit_process model e w after.

  Definition finish (work : step) w (out : completion E) after :=
    out = Finished /\ work w after.

  Definition hook_failed original e :=
    followed (announce model FailedHook)
      (followed (display e None)
        (followed (announce model OriginalException)
          (followed (display original None) (clear model e)))).

  Definition invoke_except data hook w out after :=
    match hook with
    | None =>
        finish (followed (announce model MissingHook) (display (value data) None)) w out after
    | Some fn =>
        exists result mid, invoke model fn (Except data) w result mid /\
        match result with
        | Returned x => finish (release model x None) mid out after
        | Raised e => if exits mid e then terminal e mid out after
                      else finish (hook_failed (value data) e) mid out after
        end
    end.

  (* A RuntimeError during the audit suppresses the exception hook.
     Other audit failures are reported and the hook still runs. *)
  Definition audit_except data hook w out after :=
    exists result mid, audit model hook (Except data) w result mid /\
      match result with
      | Returned _ => invoke_except data hook mid out after
      | Raised e =>
          if runtime_error model mid e then finish (clear model e) mid out after
          else exists ready, report_audit model e mid ready /\
            invoke_except data hook ready out after
      end.

  Definition print_hook data w out after :=
    exists found ready mid, quiet (clear model) (lookup model ExceptHook) w found ready /\
      let hook := match found with None => None | Some h => h end in
      audit_except data hook ready out mid /\
      match out with
      | Finished => followed (drop_optional hook None) (release_event model data None) mid after
      | Exited _ => after = mid
      end.

  Definition print_exception (set_last_vars : bool) original w out after :=
    if exits w original then terminal original w out after else
    let data := snapshot w original in
    exists ready, (if set_last_vars then publish data else keep) w ready /\
      print_hook data ready out after.

  (* A returning-call proof must rule out both SystemExit checks. *)
  Definition returning set_last_vars original w :=
    forall e after, ~ print_exception set_last_vars original w (Exited e) after.

  Lemma entered_exit flag original w out after :
    exits w original = true -> print_exception flag original w out after ->
    out = Exited original.
  Proof. intros H. unfold print_exception. rewrite H. intros [-> _]. reflexivity. Qed.

  Definition hook_exit data e :=
    exists fn before raised,
      invoke model fn (Except data) before (Raised e) raised /\ exits raised e = true.

  Lemma invoked_exit data hook w e after :
    invoke_except data hook w (Exited e) after -> hook_exit data e.
  Proof.
    destruct hook as [fn|]; [|intros [H _]; discriminate].
    intros [[x|err] [mid [Hcall Hrest]]]; [destruct Hrest as [H _]; discriminate|].
    destruct (exits mid err) eqn:Hexit; [|destruct Hrest as [H _]; discriminate].
    destruct Hrest as [H _]. injection H as ->. exists fn, w, mid. auto.
  Qed.

  Lemma audited_exit data hook w e after :
    audit_except data hook w (Exited e) after -> hook_exit data e.
  Proof.
    intros [[[]|err] [mid [_ H]]]; [now apply invoked_exit in H|].
    destruct (runtime_error model mid err); [destruct H as [H _]; discriminate|].
    destruct H as [ready [_ H]]. now apply invoked_exit in H.
  Qed.

  Lemma exit_cases flag original w e after :
    print_exception flag original w (Exited e) after ->
    (e = original /\ exits w original = true) \/ hook_exit (snapshot w original) e.
  Proof.
    unfold print_exception. destruct (exits w original) eqn:Hexit.
    - intros [H _]. injection H as ->. auto.
    - intros [ready [_ [found [before [mid [_ [H _]]]]]]].
      right. now apply audited_exit in H.
  Qed.

  Lemma safe_hook flag original w :
    exits w original = false ->
    (forall e, ~ hook_exit (snapshot w original) e) ->
    returning flag original w.
  Proof.
    intros Hentry Hhook e after H. apply exit_cases in H. destruct H as [[_ H]|H].
    - congruence.
    - now apply (Hhook e).
  Qed.

  Lemma inspected flag original w :
    (forall state, inspect model state = true) -> returning flag original w.
  Proof.
    intros Hinspect. apply safe_hook.
    - unfold exits. now rewrite Hinspect.
    - intros e [fn [before [raised [_ H]]]]. unfold exits in H.
      rewrite Hinspect in H. discriminate.
  Qed.
End Reporting.
