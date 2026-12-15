From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Indexed Construction TuplePack.
Import ListNotations.

Inductive ownership := Retain | Transfer.
Inductive grouping := Automatic | ExplicitTuple.

Fixpoint inputs {A : Type} (mode : ownership) (args : list (ownership * A)) : list A :=
  match args with
  | [] => []
  | (how,x) :: tail =>
      let rest := inputs mode tail in
      match how, mode with
      | Retain, Retain | Transfer, Transfer => x :: rest
      | _, _ => rest
      end
  end.

Lemma inputs_complete {A : Type} (args : list (ownership * A)) x :
  x ∈ args.*2 -> x ∈ inputs Retain args \/ x ∈ inputs Transfer args.
Proof.
  induction args as [|[how y] tail IH]; [by rewrite /= elem_of_nil|].
  destruct how; simpl; rewrite !elem_of_cons; tauto.
Qed.

Record build_model (W O E : Type) := BuildModel {
  tuples : tuple_model W O E;
  none_value : O;
  null_error : W -> E -> W -> Prop;
  (* If the first allocation failed, CPython tries a temporary tuple
     for disposal. Some e denotes failure of that second allocation. *)
  scratch : nat -> W -> E -> option E -> W -> Prop;
  release : O -> option E -> W -> W -> Prop
}.
Arguments BuildModel {W O E} _ _ _ _ _.
Arguments tuples {W O E} _.
Arguments none_value {W O E} _.
Arguments null_error {W O E} _.
Arguments scratch {W O E} _.
Arguments release {W O E} _.

Section Build.
  Context {W O E : Type}.
  Variable m : build_model W O E.

  (* A temporary reference created by Retain is balanced by a drop
     while its caller still holds the original. Only transferred roots
     can require finalization here. *)
  Fixpoint dispose (xs : list O) (e : E) (w after : W) : Prop :=
    match xs with
    | [] => after = w
    | x :: tail => exists mid, release m x (Some e) w mid /\ dispose tail e mid after
    end.

  Definition ignore_arguments (args : list (ownership * O)) w original e after :=
    exists fault mid, scratch m (length args) w original fault mid /\
    match fault with
    | None => e = original /\ dispose (rev (inputs Transfer args)) e mid after
    | Some new => e = new /\ dispose (inputs Transfer args) e mid after
    end.

  Definition build_tuple (args : list (ownership * O)) : effect W O E :=
    fun w out after =>
      match out with
      | Returned t => pack (tuples m) args.*2 w (Returned t) after
      | Raised e => exists original mid,
          pack (tuples m) args.*2 w (Raised original) mid /\
          ignore_arguments args mid original e after
      end.

  Definition build (how : grouping) (args : list (ownership * O)) : effect W O E :=
    match how, args with
    | Automatic, [] => succeed (none_value m)
    | Automatic, [(_,x)] => succeed x
    | _, _ => build_tuple args
    end.

  (* A lone null object argument propagates an existing failure.
     Otherwise CPython installs a SystemError. *)
  Definition null_input (saved : option E) : effect W O E :=
    match saved with
    | Some e => fun w out after => out = Raised e /\ after = w
    | None => reject (null_error m)
    end.

  Lemma one mode x w out after :
    build Automatic [(mode,x)] w out after <-> out = Returned x /\ after = w.
  Proof. done. Qed.

  Lemma pair_equiv a b w out after :
    build Automatic [a;b] w out after <-> build ExplicitTuple [a;b] w out after.
  Proof. by destruct a,b. Qed.

  Lemma tuple_contents args w t after :
    build ExplicitTuple args w (Returned t) after ->
    contents (arrays (construction (tuples m))) TuplePayload after t = Some args.*2.
  Proof. by apply packed_contents. Qed.

  Lemma tuple_error args w e after :
    build ExplicitTuple args w (Raised e) after ->
    args <> [] /\ exists original mid,
      build_error (construction (tuples m)) AllocationFailed w original mid /\
      ignore_arguments args mid original e after.
  Proof.
    intros (original & mid & Hpack & Hignore).
    destruct (pack_failure _ _ _ _ _ Hpack) as [Hne Halloc].
    split; first by intros ->. by exists original, mid.
  Qed.

  Lemma transfer_cleanup x y w e after :
    build Automatic [(Retain,x);(Transfer,y)] w (Raised e) after ->
    exists mid, release m y (Some e) mid after.
  Proof.
    intros (original & mid & _ & [fault [start [_ Hignore]]]).
    destruct fault; simpl in Hignore;
      destruct Hignore as [_ [last [Hdrop ->]]]; by exists start.
  Qed.

  Lemma disposal_order x y w e after :
    build Automatic [(Transfer,x);(Transfer,y)] w (Raised e) after ->
    exists original mid start between,
      build_error (construction (tuples m)) AllocationFailed w original mid /\
      ((scratch m 2 mid original None start /\ e = original /\
        release m y (Some e) start between /\ release m x (Some e) between after) \/
       (scratch m 2 mid original (Some e) start /\
        release m x (Some e) start between /\ release m y (Some e) between after)).
  Proof.
    intros H. apply pair_equiv in H.
    destruct (tuple_error _ _ _ _ H) as
      (_ & original & mid & Halloc & fault & start & Hscratch & Hignore).
    destruct fault; simpl in Hignore;
      destruct Hignore as [-> [between [Hdrop [last [Hnext ->]]]]];
      exists original, mid, start, between; split; first done.
    - right. done.
    - done.
    - left. done.
  Qed.
End Build.
