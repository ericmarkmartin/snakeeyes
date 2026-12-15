From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Integral Errors SourceLine.
Local Open Scope Z_scope.

Inductive attribute :=
  | LineNo | Offset | EndLineNo | EndOffset | Filename | SourceText | Message | PrintFileAndLine.

Record location_model (W O E : Type) := {
  sources : source_model W O E;
  view : exception_view W O E;
  integers : integral_model W O E;
  (* The byte-filename entry points call the filesystem decoder with
     the original exception still pending. Record both observations. *)
  decode_pending : E -> text -> W -> api_result O E -> option E -> W -> Prop;
  exact_syntax_error : W -> E -> bool;
  assign : E -> attribute -> O -> effect W unit E;
  has_attr : E -> attribute -> effect W bool E;
  stringify : E -> effect W O E;
  (* A successful line read can still leave a tokenizer error pending.
     Keep this assignment and the optional non-SyntaxError fields
     separate from ordinary callbacks that start with a clear indicator. *)
  diagnostic_set_text : E -> O -> E -> W -> option E -> W -> Prop;
  diagnostic_extras : E -> E -> W -> W -> Prop
}.
Arguments sources {W O E} _.
Arguments view {W O E} _.
Arguments integers {W O E} _.
Arguments decode_pending {W O E} _.
Arguments exact_syntax_error {W O E} _.
Arguments assign {W O E} _.
Arguments has_attr {W O E} _.
Arguments stringify {W O E} _.
Arguments diagnostic_set_text {W O E} _.
Arguments diagnostic_extras {W O E} _.

Definition step (W : Type) := W -> W -> Prop.
Definition skip {W} : step W := fun w after => after = w.
Definition follow {W} (first second : step W) : step W :=
  fun w after => exists mid, first w mid /\ second mid after.

Section Location.
  Context {W O E : Type}.
  Variable model : location_model W O E.
  Let src := sources model.
  Let none := none_object (view model).

  (* The CPython 3.13 byte-filename wrapper clears a failed decode
     before calling a routine that requires a pending exception. *)
  Definition usable (filename : option text) w e :=
    match filename with
    | None => True
    | Some raw =>
        (exists obj after, decode_pending model e raw w (Returned obj) (Some e) after) /\
        (forall out err after, decode_pending model e raw w out err after ->
           exists obj s, out = Returned obj /\ err = Some e /\
             string_view (strings (codecs src)) after obj s)
    end.

  Definition attempt {A} (action : effect W A E) (next : option A -> step W) : step W :=
    fun w after => exists out ready, quiet (clear src) action w out ready /\ next out ready after.

  Definition write e key value : step W :=
    fun w after => exists out, quiet (clear src) (assign model e key value) w out after.

  Definition store_temp e key value :=
    follow (write e key value) (release src value None).

  (* Failure to allocate the line number skips its assignment. Each
     other position field falls back to Python None on failure. *)
  Definition number e key n (fallback_none : bool) :=
    attempt (construct (integers model) MakeInt n) (fun value =>
      match value with
      | Some obj => store_temp e key obj
      | None => if fallback_none then write e key none else skip
      end).

  Definition optional_number e key n :=
    if n <? 0 then write e key none else number e key n true.

  Definition positions e line col :=
    follow (number e LineNo line false)
      (follow (optional_number e Offset col)
        (follow (optional_number e EndLineNo line) (write e EndOffset none))).

  Definition when_missing e key (fallback : step W) :=
    attempt (has_attr model e key) (fun found =>
      match found with Some false => fallback | _ => skip end).

  Definition add_message e :=
    when_missing e Message (attempt (stringify model e) (fun value =>
      match value with Some obj => store_temp e Message obj | None => skip end)).

  Definition extra_fields e : step W :=
    fun w => if exact_syntax_error model w e then skip w
      else follow (add_message e)
        (when_missing e PrintFileAndLine (write e PrintFileAndLine none)) w.

  Definition finish_diagnostic e secondary : step W :=
    fun w =>
      if exact_syntax_error model w e then
        release src (instance (view model) secondary) (Some e) w
      else diagnostic_extras model e secondary w.

  Definition source_tail e found err : step W :=
    match found, err with
    | None, None => extra_fields e
    | None, Some secondary => follow (clear src secondary) (extra_fields e)
    | Some value, None => follow (store_temp e SourceText value) (extra_fields e)
    | Some value, Some secondary =>
        fun w after => exists pending ready dropped,
          diagnostic_set_text model e value secondary w pending ready /\
          release src value pending ready dropped /\
          match pending with
          | None => extra_fields e dropped after
          | Some diagnostic => finish_diagnostic e diagnostic dropped after
          end
    end.

  Definition source_info e file line : step W :=
    match file with
    | None => extra_fields e
    | Some obj =>
        follow (write e Filename obj) (fun w after =>
          exists found err ready, read_line src obj line w found err ready /\
            source_tail e found err ready after)
    end.

  (* Attribute updates run with the original exception detached.
     Reinstall that same instance after all diagnostic callbacks. *)
  Definition annotate e file line col :=
    follow (positions e line col) (source_info e file line).

  Definition location e filename line col : step W :=
    match filename with
    | None => annotate e None line col
    | Some raw => fun w after =>
        exists obj decoded annotated,
          decode_pending model e raw w (Returned obj) (Some e) decoded /\
          annotate e (Some obj) line col decoded annotated /\
          release src obj (Some e) annotated after
    end.

  Lemma no_column e key col :
    col < 0 -> optional_number e key col = write e key none.
  Proof. intros H. apply Z.ltb_lt in H. unfold optional_number. now rewrite H. Qed.

  Lemma exact_without_file e line col w after :
    (forall ready, positions e line col w ready -> exact_syntax_error model ready e = true) ->
    location e None line col w after <-> positions e line col w after.
  Proof.
    intros Hexact. split.
    - intros [ready [Hpos Hextra]]. simpl in Hextra.
      unfold extra_fields in Hextra. rewrite (Hexact _ Hpos) in Hextra.
      unfold skip in Hextra. now subst after.
    - intros Hpos. exists after. split; [assumption|].
      simpl. unfold extra_fields. now rewrite (Hexact _ Hpos).
  Qed.

  Lemma write_outcomes e key value w after :
    write e key value w after <->
    assign model e key value w (Returned tt) after \/
    exists secondary mid, assign model e key value w (Raised secondary) mid /\
       clear src secondary mid after.
  Proof.
    split.
    - intros [[[]|] H]; [left|right]; exact H.
    - intros [H|H]; [exists (Some tt)|exists None]; exact H.
  Qed.
End Location.
