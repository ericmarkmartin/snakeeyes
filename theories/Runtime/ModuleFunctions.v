From Stdlib Require Import List Bool ZArith.
From SnakeEyes.Runtime Require Import Result Effects Names Modules MethodDef CFunctions.
Import ListNotations.

Record method_model (W O D Fn E : Type) := {
  objects : module_model W O D E;
  builtins : function_model W O Fn E;
  bad_binding : method_def Fn -> W -> E -> W -> Prop
}.
Arguments objects {W O D Fn E} _.
Arguments builtins {W O D Fn E} _.
Arguments bad_binding {W O D Fn E} _.

Definition forbidden {Fn} (d : method_def Fn) :=
  class_method (method_flags d) || static_method (method_flags d).

Lemma eligible {Fn} (d : method_def Fn) :
  forbidden d = false <-> module_method d.
Proof. apply orb_false_iff. Qed.

Section Methods.
  Context {W O D Fn E : Type}.
  Variable m : method_model W O D Fn E.
  Let mm := objects m.
  Let release := release_value mm.

  Definition attach target (d : method_def Fn) function :=
    cleanup release function
      (name_write (names mm) AttrName target (method_name d) (Some function)).

  Definition install target name (d : method_def Fn) : effect W unit E :=
    if forbidden d then reject (bad_binding m d)
    else chain (create (builtins m) d (Some target) (Some name) None)
      (attach target d).

  (* The constructor captures the same name object for every entry.
     Attribute assignment and the release of each temporary can both
     run callbacks. An error does not roll back earlier assignments. *)
  Fixpoint install_table target name (ds : list (method_def Fn)) : effect W unit E :=
    match ds with
    | [] => succeed tt
    | d :: rest => chain (install target name d) (fun _ => install_table target name rest)
    end.

  Definition add_functions target ds :=
    chain (metadata mm ModuleName target) (fun name =>
      cleanup release name (install_table target name ds)).

  Lemma attached target name d w after :
    install target name d w (Returned tt) after ->
    module_method d /\
    exists f made assigned,
      inspect (builtins m) made f = Some (Builtin d (Some target) (Some name) None) /\
      name_write (names mm) AttrName target (method_name d) (Some f)
        made (Returned tt) assigned /\ release f None assigned after.
  Proof.
    unfold install. destruct (forbidden d) eqn:Hflags.
    - intros [e [Hbad _]]. discriminate.
    - rewrite chain_returned. intros [f [made [Hmade [assigned [Hwrite Hrelease]]]]].
      apply created in Hmade. split; [now apply eligible|].
      exists f, made, assigned. split; [exact (proj1 Hmade)|]. auto.
  Qed.

  Lemma prefix_on_failure target name ds w e after :
    install_table target name ds w (Raised e) after ->
    exists done failed rest mid, ds = done ++ failed :: rest /\
      install_table target name done w (Returned tt) mid /\
      install target name failed mid (Raised e) after.
  Proof.
    revert w. induction ds as [|d ds IH]; intros w H.
    - destruct H as [Hbad _]. discriminate.
    - simpl in H. apply chain_raised in H.
      destruct H as [Hbad|[[] [ready [Hok Hrest]]]].
      + exists [], d, ds, w. repeat split; auto.
      + destruct (IH ready Hrest) as [done [failed [rest [mid [-> [Hdone Hbad]]]]]].
        exists (d :: done), failed, rest, mid. split; [reflexivity|].
        split; [|assumption]. simpl. apply chain_returned. exists tt, ready. auto.
  Qed.

  Lemma empty_table target w out after :
    add_functions target [] w out after <->
    (exists e, out = Raised e /\ metadata mm ModuleName target w (Raised e) after) \/
    (exists name mid, out = Returned tt /\ metadata mm ModuleName target w (Returned name) mid /\
      release name None mid after).
  Proof.
    unfold add_functions. split.
    - intros [[name|e] [mid [Hname H]]].
      + destruct H as [ready [[-> ->] Hrelease]]. right. exists name, mid. auto.
      + destruct H as [-> ->]. left. exists e. auto.
    - intros [[e [-> H]]|[name [mid [-> [Hname Hrelease]]]]].
      + exists (Raised e), after. auto.
      + exists (Returned name), mid. split; [assumption|].
        exists mid. split; [split; reflexivity|assumption].
  Qed.
  Definition failure target ds w e after :=
    metadata mm ModuleName target w (Raised e) after \/
    exists name read done failed rest mid dropped,
      metadata mm ModuleName target w (Returned name) read /\
      ds = done ++ failed :: rest /\
      install_table target name done read (Returned tt) mid /\
      install target name failed mid (Raised e) dropped /\
      release name (Some e) dropped after.

  Lemma partial_install target ds w e after :
    add_functions target ds w (Raised e) after -> failure target ds w e after.
  Proof.
    unfold add_functions. rewrite chain_raised.
    intros [H|[name [read [Hread [dropped [Hwalk Hrelease]]]]]]; [now left|].
    destruct (prefix_on_failure _ _ _ _ _ _ Hwalk)
      as [done [failed [rest [mid [Hds [Hdone Hbad]]]]]].
    right. exists name, read, done, failed, rest, mid, dropped. repeat split; assumption.
  Qed.
End Methods.
