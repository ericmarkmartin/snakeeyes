From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop.

(* A table with two unary native functions and any collection of Python
   frames. The resolver identifies callable objects, independently of the
   names a program uses for them. OtherEntry also handles arity errors. *)
Inductive callback := Echo | Relay.

Section Example.
  Context {W Id E Frame : Type}.
  Variable identify : Id -> W -> destination Frame callback.
  Variable execute : Frame -> positional W Id E.
  Variable fallback : positional W Id E.
  Implicit Types (xs : list Id) (k : destination Frame callback).

  Definition select_entry f xs w :=
    match identify f w, xs with
    | NativeEntry c, [_] => NativeEntry c
    | NativeEntry _, _ => OtherEntry
    | dest, _ => dest
    end.

  Definition empty_call x : effect W Id E := λ w,
    match identify x w with
    | PythonFrame frame => execute frame x [] w
    | _ => fallback x [] w
    end.

  Definition run_body k : positional W Id E := λ f xs,
    match k, xs with
    | PythonFrame frame, _ => execute frame f xs
    | NativeEntry Echo, [x] => succeed x
    | NativeEntry Relay, [x] => empty_call x
    | _, _ => fallback f xs
    end.

  Definition registry := CallSemantics select_entry run_body.

  Lemma select_one f x w :
    resolve registry f [x] w = identify f w.
  Proof. rewrite /registry /= /select_entry. by destruct (identify f w). Qed.

  Lemma select_empty x w :
    call registry x [] w = empty_call x w.
  Proof. rewrite /call /registry /= /select_entry /empty_call. by destruct (identify x w). Qed.

  Lemma unary_arity f xs w c :
    resolve registry f xs w = NativeEntry c -> exists x, xs = [x].
  Proof.
    rewrite /registry /= /select_entry.
    destruct (identify f w), xs as [|x [|y xs]]; try discriminate. by exists x.
  Qed.

  Lemma registered_echo : unary_entry registry (NativeEntry Echo) succeed.
  Proof.
    intros f xs w Hentry. destruct (unary_arity _ _ _ _ Hentry) as [x ->].
    exists x. split; first done. reflexivity.
  Qed.

  Lemma registered_relay : unary_entry registry (NativeEntry Relay) (relay registry).
  Proof.
    intros f xs w Hentry. destruct (unary_arity _ _ _ _ Hentry) as [x ->].
    exists x. split; first done. intros out after. by rewrite /relay select_empty.
  Qed.

  Theorem enter_echo f x w out after :
    identify f w = NativeEntry Echo ->
    call registry f [x] w out after <-> out = Returned x /\ after = w.
  Proof.
    intros He. apply (call_unary _ _ _ _ _ _ _ _ registered_echo). by rewrite select_one.
  Qed.

  Theorem reenter_python f x w body out after :
    identify f w = NativeEntry Relay -> identify x w = PythonFrame body ->
    call registry f [x] w out after <-> execute body x [] w out after.
  Proof.
    intros Hr Hp. apply (nested_frame registry (NativeEntry Relay) f x w body out after registered_relay).
    - by rewrite select_one.
    - by rewrite /registry /= /select_entry Hp.
  Qed.
End Example.
