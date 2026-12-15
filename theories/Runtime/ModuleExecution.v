From Stdlib Require Import List ZArith.
From SnakeEyes.Runtime Require Import Result Effects OnError Text Modules ModuleDef
  ExtensionDef ModuleCreation.
Import ListNotations.
Local Open Scope Z_scope.

Inductive issue := SilentExec | UnreportedExec | UnknownSlot (id : Z).

Record execution (W O D Fn E : Type) := {
  construction : creation W O D Fn E;
  (* This includes callback-specific state requirements and keeping
     the cached name valid for possible diagnostics after reentry. *)
  admissible : W -> D -> O -> Prop;
  invoke_exec : Fn -> O -> W -> Z -> option E -> W -> Prop;
  diagnostic : issue -> text -> option E -> W -> E -> W -> Prop
}.
Arguments construction {W O D Fn E} _.
Arguments admissible {W O D Fn E} _.
Arguments invoke_exec {W O D Fn E} _.
Arguments diagnostic {W O D Fn E} _.

Section Execution.
  Context {W O D Fn E : Type}.
  Variable m : execution W O D Fn E.
  Let cm := construction m.
  Let em := ext cm.
  Let mm := module_ops em.
  Let desc := body em.
  Let release := release_value mm.
  Local Notation status := (effect W unit E).

  Definition check_result nm (code : Z) (err : option E) : status :=
    match Z.eqb code 0, err with
    | true, None => succeed tt
    | false, Some e => fun w out after => out = Raised e /\ after = w
    | true, Some e => reject (diagnostic m UnreportedExec nm (Some e))
    | false, None => reject (diagnostic m SilentExec nm None)
    end.

  Definition callback x nm fn : status :=
    fun w out after => exists code err mid,
      invoke_exec m fn x w code err mid /\ check_result nm code err mid out after.

  Lemma callback_ok x nm fn w after :
    callback x nm fn w (Returned tt) after <-> invoke_exec m fn x w 0 None after.
  Proof.
    split; [|intros H; exists 0, None, after; split; [assumption|split; reflexivity]].
    intros (code & err & mid & Hcall & Hresult). unfold check_result in Hresult.
    destruct (Z.eqb_spec code 0) as [->|Hnz], err as [e|].
    - destruct Hresult as [? [H _]]. discriminate.
    - destruct Hresult as [_ ->]. assumption.
    - destruct Hresult as [H _]. discriminate.
    - destruct Hresult as [? [H _]]. discriminate.
  Qed.

  (* ExecDef does a second walk, even on repeated direct calls. It
     ignores creation-only entries and stops at the first failure. *)
  Fixpoint walk x nm (xs : list (slot Fn)) : status :=
    match xs with
    | [] => succeed tt
    | Execute f :: rest => chain (callback x nm f) (fun _ => walk x nm rest)
    | Unknown id :: _ => reject (diagnostic m (UnknownSlot id) nm None)
    | _ :: rest => walk x nm rest
    end.

  Lemma stop_at_failure x nm prefix suffix w e after :
    walk x nm prefix w (Raised e) after ->
    walk x nm (prefix ++ suffix) w (Raised e) after.
  Proof.
    induction prefix as [|entry rest IH] in w |- *.
    - intros [H _]. discriminate.
    - destruct entry; simpl; auto. rewrite !chain_raised.
      intros [H|[u [mid [H Hrest]]]]; [left; assumption|].
      right. exists u, mid. auto.
  Qed.

  Definition allocate d x : status :=
    let n := size (desc d) in
    if n <? 0 then succeed tt else ensure_state em x n.

  Definition execute d x :=
    chain (metadata_bytes mm ModuleName x) (fun raw =>
      chain (allocate d x) (fun _ => walk x (c_prefix raw) (entries (desc d)))).

  (* A client may hand the new reference back on success. It has to
     drop that same reference on failure even when execution partly
     initialized the module. *)
  Definition start d x : effect W O E :=
    on_error release x (chain (execute d x) (fun _ => succeed x)).

  Lemma started d x w y after :
    start d x w (Returned y) after <-> y = x /\ execute d x w (Returned tt) after.
  Proof.
    unfold start. rewrite keep_success, chain_returned.
    split.
    - intros [[] [mid [Hexec [Heq ->]]]]. injection Heq as ->. auto.
    - intros [-> H]. exists tt, after. split; [assumption|split; reflexivity].
  Qed.

  Lemma abandoned d x w e after :
    start d x w (Raised e) after <->
    exists failed, execute d x w (Raised e) failed /\ release x (Some e) failed after.
  Proof.
    split.
    - intros [failed [H Hdrop]]. exists failed. split; [|assumption].
      apply chain_raised in H. destruct H as [H|[u [last [_ [H _]]]]]; [assumption|discriminate].
    - intros [failed [H Hdrop]]. exists failed. split; [apply chain_raised; left|]; assumption.
  Qed.

  Variable limit : Z.

  Definition load d spec :=
    chain (multi cm limit d spec abi_version) (start d).

  (* The header stays with this client across execution and the
     optional release. In this profile callbacks cannot reset the
     definition's process index while the client holds that storage. *)
  Definition safe_load d spec w :=
    forall x made, multi cm limit d spec abi_version w (Returned x) made ->
      admissible m made d x /\
      forall out after, start d x made out after ->
        index (numbers em) made d = index (numbers em) after d.

  Lemma loaded d spec w x after :
    load d spec w (Returned x) after <->
    exists made, multi cm limit d spec abi_version w (Returned x) made /\
                 execute d x made (Returned tt) after.
  Proof.
    unfold load. rewrite chain_returned. split.
    - intros [y [made [Hmade H]]]. apply started in H. destruct H as [-> H]. eauto.
    - intros [made [Hmade H]]. exists x, made. split; [assumption|apply started; auto].
  Qed.

  Lemma failed d spec w e after :
    load d spec w (Raised e) after <->
    multi cm limit d spec abi_version w (Raised e) after \/
    exists x made failed,
      multi cm limit d spec abi_version w (Returned x) made /\
      execute d x made (Raised e) failed /\ release x (Some e) failed after.
  Proof.
    unfold load. rewrite chain_raised.
    split; intros [H|H]; [left; exact H|right|left; exact H|right].
    - destruct H as [x [made [Hmade H]]]. apply abandoned in H.
      destruct H as [err [Hrun Hdrop]]. exists x, made, err. auto.
    - destruct H as [x [made [err [Hmade [Hrun Hdrop]]]]].
      exists x, made. split; [assumption|apply abandoned; eauto].
  Qed.
End Execution.
