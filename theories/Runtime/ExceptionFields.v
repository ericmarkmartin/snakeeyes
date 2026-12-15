From Stdlib Require Import ZArith List.
From SnakeEyes.Runtime Require Import Result Exception Errors.

Inductive link := Cause | ContextLink.
Inductive field := Args | Trace | Link (which : link).
Inductive trace_error := DeleteTrace | WrongTraceType.

(* These are the stored BaseException fields. A Python subclass's
   __getattribute__ or property is not involved in reading them. *)
Record field_model (W O E : Type) := {
  view : exception_view W O E;
  args : W -> E -> O;
  linked : link -> W -> E -> option O;
  suppressed : W -> E -> bool;
  type_name : W -> O -> list Z;
  is_trace : W -> O -> Prop;
  install : field -> E -> option O -> W -> W -> Prop;
  release_field : option E -> O -> W -> W -> Prop;
  bad_trace : trace_error -> W -> E -> W -> Prop
}.
Arguments view {W O E} _.
Arguments args {W O E} _.
Arguments linked {W O E} _.
Arguments suppressed {W O E} _.
Arguments type_name {W O E} _.
Arguments is_trace {W O E} _.
Arguments install {W O E} _.
Arguments release_field {W O E} _.
Arguments bad_trace {W O E} _.

Section Fields.
  Context {W O E : Type}.
  Variable model : field_model W O E.

  Definition stored f w e :=
    match f with
    | Args => Some (args model w e)
    | Trace => traceback (view model) w e
    | Link which => linked model which w e
    end.

  (* A finalizer of the previous field may observe the new value, then
     change it again. The equalities apply at commit, before that release. *)
  Definition commit f e value w mid :=
    install model f e value w mid /\
    stored f mid e = value /\
    (forall other, other <> f -> stored other mid e = stored other w e) /\
    suppressed model mid e =
      match f with Link Cause => true | _ => suppressed model w e end.

  Definition replace f e value w err after :=
    exists mid, commit f e value w mid /\
      clear_effect (release_field model err) (stored f w e) mid after.

  Lemma cause_before_release e value w err after :
    replace (Link Cause) e value w err after ->
    exists mid, linked model Cause mid e = value /\ suppressed model mid e = true /\
      clear_effect (release_field model err) (linked model Cause w e) mid after.
  Proof. intros [mid [[_ [Hvalue [_ Hflag]]] Hdrop]]. exists mid. auto. Qed.

  Lemma first_cause e value w err after :
    linked model Cause w e = None ->
    replace (Link Cause) e value w err after ->
    linked model Cause after e = value /\ suppressed model after e = true.
  Proof.
    intros Hnone H. apply cause_before_release in H.
    destruct H as [mid [Hvalue [Hflag Hdrop]]].
    rewrite Hnone in Hdrop. simpl in Hdrop. subst. auto.
  Qed.

  (* SetTraceback clears with Python None. A NULL pointer requests deletion
     and raises TypeError. The Cause and Context setters instead clear on NULL. *)
  Inductive set_trace (e : E) (w : W) : option O -> api_result unit E -> W -> Prop :=
  | ClearTrace after : replace Trace e None w None after ->
      set_trace e w (Some (none_object (view model))) (Returned tt) after
  | SetTrace tb after : is_trace model w tb -> tb <> none_object (view model) ->
      replace Trace e (Some tb) w None after ->
      set_trace e w (Some tb) (Returned tt) after
  | DeleteRejected ex after : bad_trace model DeleteTrace w ex after ->
      set_trace e w None (Raised ex) after
  | InvalidTrace obj ex after : ~ is_trace model w obj -> obj <> none_object (view model) ->
      bad_trace model WrongTraceType w ex after ->
      set_trace e w (Some obj) (Raised ex) after.

  Lemma clear_trace e w out after :
    set_trace e w (Some (none_object (view model))) out after ->
    out = Returned tt /\ replace Trace e None w None after.
  Proof. intros H. inversion H; subst; intuition. Qed.
End Fields.
