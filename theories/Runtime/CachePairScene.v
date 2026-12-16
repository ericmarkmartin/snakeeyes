From Stdlib Require Import List Bool ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result CacheProgram CacheBuilder.
Require SnakeEyes.Runtime.CacheScene SnakeEyes.Runtime.CacheInstallScene.
Import ListNotations.
Local Open Scope list_scope.

(* The second key is a distinct, equal str subclass. Its hash can
   change the slot before either read. A release callback can change
   it once more while the caller already holds the answer. *)
Inductive mode :=
  | Same | Other | PythonNone | Missing | KeyError | Invalid
  | KeyAsValue | SecondSwap | SecondDelete | SecondError | AtRelease.

Definition key := CacheScene.transient.

Record scene := Scene {
  schedule : mode;
  installation : CacheInstallScene.scene;
  observations : list CacheScene.event
}.

Definition initial k :=
  match k with Invalid => CacheInstallScene.BadInput | _ => CacheInstallScene.Absent end.
Definition input k := CacheInstallScene.input (initial k).
Definition start k := Scene k (CacheInstallScene.start (initial k)) [].
Definition slot s := CacheInstallScene.slot (installation s).

Definition lift {A B} (op : A -> CacheInstallScene.scene ->
    api_result B nat * CacheInstallScene.scene) a s :=
  let r := op a (installation s) in
  (r.1,Scene (schedule s) r.2 (observations s)).

Definition reset (s : CacheInstallScene.scene) target :=
  CacheInstallScene.Scene (CacheInstallScene.plan s) target
    (CacheInstallScene.built s) (CacheInstallScene.history s).
Definition step s ev target :=
  Scene (schedule s) (reset (installation s) target) (observations s ++ [ev]).
Definition emit s ev := step s ev (slot s).

Definition transition s :=
  match observations s, schedule s with
  | [], Other | [], AtRelease | _::_, SecondSwap => CacheScene.Old
  | [], PythonNone => CacheScene.Blocked
  | [], KeyAsValue => CacheScene.Brief
  | [], Missing | [], KeyError | _::_, SecondDelete | _::_, SecondError =>
      CacheScene.Missing
  | _, _ => slot s
  end.

Definition fails s :=
  match observations s, schedule s with
  | [], KeyError | _::_, SecondError => true
  | _, _ => false
  end.

Definition read route (args : nat * nat) s :=
  if Nat.eqb args.2 key then
    let target := transition s in
    let out := if fails s then Raised CacheScene.key_error else Returned (CacheScene.value target) in
    (out,step s (CacheScene.Read route args.1) target)
  else lift (CacheInstallScene.probe route) args s.

(* Normal modules have __spec__ set to Python None. Reading its
   _initializing attribute fails cleanly. The str key has no spec. *)
Definition field attr x s : api_result (option nat) nat * scene :=
  if Nat.eqb attr CacheScene.spec_key then
    (Returned (if Nat.eqb x key then None else Some CacheScene.none_value),
      emit s (CacheScene.Spec x))
  else (Returned None,emit s (CacheScene.Flag x)).

Definition release x err s :=
  match observations s with
  | [] => Scene (schedule s)
      (CacheInstallScene.emit (installation s) (CacheInstallScene.Release x err)) []
  | _::_ =>
      let target := match schedule s with
        | AtRelease => if Nat.eqb x CacheScene.replacement then CacheScene.Blocked else slot s
        | _ => slot s
        end in
      step s (CacheScene.Release x err) target
  end.

Definition lookups : program scene nat := {|
  mapping := λ _, CacheScene.primary;
  exact := λ s, CacheInstallScene.direct (installation s);
  null_object := CacheScene.none_value;
  spec_name := CacheScene.spec_key;
  flag_name := CacheScene.flag_key;
  query := read;
  attribute := field;
  evaluate := λ _ s, (Returned false,s);
  invoke := λ _ s, (Raised CacheScene.wait_error,s);
  dispose := release;
  prune := λ e s, emit s (CacheScene.Trim e)
|}.

Definition operations : builder scene nat := {|
  callbacks := lookups;
  module_dict := λ s, CacheInstallScene.registry (installation s);
  named_dict := λ s, CacheInstallScene.named (installation s);
  allocate := lift CacheInstallScene.build;
  assign := lift CacheInstallScene.write;
  translate := lift CacheInstallScene.decode;
  chars := λ s, chars CacheInstallScene.operations (installation s);
  strict := λ s, strict CacheInstallScene.operations (installation s)
|}.

Lemma lifted {A B} op (a : A) s (r : api_result B nat) after :
  lift op a s = (r,after) -> op a (installation s) = (r,installation after).
Proof.
  unfold lift. destruct (op a (installation s)) as [value next]. by intros [= <- <-].
Qed.

Lemma initialized : initializes operations.
Proof.
  intros name s x after. intros H.
  exact (CacheInstallScene.initialized name (installation s) x (installation after)
    (lifted _ _ _ _ _ H)).
Qed.

Lemma decoded : decodes operations.
Proof.
  intros bytes s x after. intros H.
  exact (CacheInstallScene.decoded bytes (installation s) x (installation after)
    (lifted _ _ _ _ _ H)).
Qed.
