From Stdlib Require Import List ZArith.
From SnakeEyes.Runtime Require Import Result Effects Exception Errors Raise Text Codecs
  StringFormat FormattedObjects WarningPolicy Warnings.
Import ListNotations.

Record error_format (W O E : Type) := {
  exceptions_api : error_model W O E;
  clear : E -> W -> W -> Prop;
  (* Formatting the SystemError for an invalid class invokes repr,
     which may itself raise. *)
  invalid_class : O -> raising W E
}.
Arguments exceptions_api {W O E} _.
Arguments clear {W O E} _.
Arguments invalid_class {W O E} _.

Section Exceptions.
  Context {W O E : Type}.
  Variable m : error_format W O E.
  Let em := exceptions_api m.
  Let ev := exceptions em.

  Definition set_message cls msg : raising W E :=
    fun w e after => exists mid,
      ((class_valid ev w cls /\ set_object em cls (Some msg) w e mid) \/
       (~class_valid ev w cls /\ invalid_class m cls w e mid)) /\
      release_message em msg e mid after.

  (* Clearing a preexisting indicator comes first. Destruction may
     reenter the interpreter and change the state used for formatting. *)
  Definition raise_format cls pat value saved : raising W E :=
    fun w e after => exists ready, clear_effect (clear m) saved w ready /\
      then_raise (construct (message_codec em) Unicode pat value)
        (set_message cls) ready e after.

  Lemma clear_first cls pat value old w e after :
    raise_format cls pat value (Some old) w e after <->
    exists ready, clear m old w ready /\ raise_format cls pat value None ready e after.
  Proof.
    split.
    - intros [ready [Hclear H]]. exists ready. split; [assumption|].
      exists ready. split; [reflexivity|assumption].
    - intros [ready [Hclear [again [Heq H]]]]. simpl in Heq. subst again. exists ready. auto.
  Qed.

  Lemma formatted cls pat value saved w e after :
    raise_format cls pat value saved w e after ->
    exists ready, clear_effect (clear m) saved w ready /\
      (construct (message_codec em) Unicode pat value ready (Raised e) after \/
       exists msg made, string_view (strings (message_codec em)) made msg (unicode pat value) /\
         set_message cls msg made e after).
  Proof.
    intros [ready [Hclear [Hbad|[msg [made [Hmade Hset]]]]]].
    - exists ready. auto.
    - exists ready. split; [assumption|]. right. exists msg, made.
      split; [exact (built _ _ _ _ _ _ _ Hmade)|assumption].
  Qed.
End Exceptions.

Inductive warning_kind := WarnFormat | Resource.

Record warning_format (W O E : Type) := {
  base : warning_model W O E;
  resource_class : O;
  show_resource : O -> notice O -> effect W unit E
}.
Arguments base {W O E} _.
Arguments resource_class {W O E} _.
Arguments show_resource {W O E} _.

Section Warnings.
  Context {W O E : Type}.
  Variable m : warning_format W O E.
  Let wm := base m.
  Let rules := policy wm.
  Let em := errors rules.
  Let none := none_object (exceptions em).

  (* The optional source changes only display. In particular it never
     changes the category, the registry key or filter selection. *)
  Definition source_rules obj : warning_policy W O E :=
    {| errors := em; probe := probe rules; insert := insert rules;
       known_filters := known_filters rules; lookup := lookup rules;
       show_warning := show_resource m obj; unrecognized := unrecognized rules |}.

  Definition with_source obj : warning_model W O E :=
    {| policy := source_rules obj; warning_class := warning_class wm;
       runtime_warning := runtime_warning wm; same := same wm; frames := frames wm;
       setup := setup wm; dictionary := dictionary wm;
       invalid_registry := invalid_registry wm; module_for := module_for wm;
       make_warning := make_warning wm; make_key := make_key wm;
       release := Warnings.release wm |}.

  Definition options which first :=
    match which, first with
    | WarnFormat, _ | Resource, None => wm
    | Resource, Some x => if same wm x none then wm else with_source x
    end.

  Definition category_arg which (first : option O) :=
    match which with WarnFormat => first | Resource => Some (resource_class m) end.

  Definition allowed which first w :=
    match which with WarnFormat => admissible wm w first | Resource => True end.

  Definition warn which first level pat value :=
    let model := options which first in
    let cls := category_arg which first in
    chain (construct (message_codec em) Unicode pat value)
      (fun msg => cleanup (Warnings.release wm) msg
        (chain (context model level) (at_frame model cls msg))).

  Lemma none_source level pat value :
    warn Resource (Some none) level pat value = warn Resource None level pat value.
  Proof. unfold warn, options. destruct (same wm none none); [reflexivity|contradiction]. Qed.

  Lemma resource_first obj n w out after :
    select (source_rules obj) n w out after <-> select rules n w out after.
  Proof. split; trivial. Qed.

  Lemma resource_display obj n :
    apply_action (source_rules obj) n Always = show_resource m obj n.
  Proof. reflexivity. Qed.

  Lemma resource_ignored obj n :
    apply_action (source_rules obj) n Ignore = succeed tt.
  Proof. reflexivity. Qed.
End Warnings.
