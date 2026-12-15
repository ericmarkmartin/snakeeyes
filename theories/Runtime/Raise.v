From SnakeEyes.Runtime Require Import Result Effects Errors.

Definition raising (W E : Type) := W -> E -> W -> Prop.

Definition then_raise {W A E} (first : effect W A E) (next : A -> raising W E) :
    raising W E :=
  fun w e after => first w (Raised e) after \/
    exists x mid, first w (Returned x) mid /\ next x mid e after.

Definition on_raise {W O E} (release : O -> option E -> W -> W -> Prop)
    (x : O) (action : raising W E) : raising W E :=
  fun w e after => exists ready, action w e ready /\ release x (Some e) ready after.

Lemma then_raise_succeed {W A E} (x : A) (next : A -> raising W E) w e after :
  then_raise (succeed x) next w e after <-> next x w e after.
Proof.
  split.
  - intros [[H _]|[y [mid [[H ->] Hy]]]]; [discriminate|].
    injection H as ->. assumption.
  - right. exists x, w. unfold succeed. auto.
Qed.

(* The import and errno convenience calls both invoke an arbitrary
   constructor, install an exception using the result's actual type,
   and drop their temporary reference while the error is pending. *)
Record raiser (W O E : Type) := {
  errors : error_model W O E;
  invalid_result : O -> raising W E;
  release : O -> option E -> W -> W -> Prop
}.
Arguments errors {W O E} _.
Arguments invalid_result {W O E} _.
Arguments release {W O E} _.

Section Install.
  Context {W O E : Type}.
  Variable model : raiser W O E.
  Let view := exceptions (errors model).

  Definition install (value : O) : raising W E :=
    fun w => match instance_of view w value with
    | Some ex => set_object (errors model) (class_of view w ex) (Some value) w
    | None => invalid_result model value w
    end.

  Definition raise_constructed (make : effect W O E) :=
    then_raise make (fun value => on_raise (release model) value (install value)).

  Lemma installed_instance make w e after :
    raise_constructed make w e after ->
    make w (Raised e) after \/
    exists x mid ready,
      make w (Returned x) mid /\
      ((exists ex, instance_of view mid x = Some ex /\
          set_object (errors model) (class_of view mid ex) (Some x) mid e ready) \/
       (instance_of view mid x = None /\ invalid_result model x mid e ready)) /\
      release model x (Some e) ready after.
  Proof.
    intros [H|[x [mid [Hmake [ready [Hset Hdrop]]]]]]; [auto|].
    right. exists x, mid, ready. split; [assumption|]. split; [|assumption].
    unfold install in Hset. destruct (instance_of view mid x) as [ex|] eqn:Hinstance.
    - left. exists ex. auto.
    - auto.
  Qed.
End Install.
