From Stdlib Require Import String ZArith PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop Lookup
  BuiltinGetattr BuiltinHasattr.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame CallAgreement
  GetattrGuard HasattrGuard GetterHeap PresenceGraph PresenceLookup.

Local Open Scope nat_scope.
Local Open Scope string_scope.

Module WatchCall.
  Import Watched FieldTest.
  Inductive test := ReadAttribute | CheckPresence.
  Definition function which := match which with ReadAttribute => 10 | CheckPresence => 3 end.
  Definition keep (pinned : bool) := if pinned then 14 else 2.
  Definition answer which := match which with ReadAttribute => 14 | CheckPresence => 26 end.
  Definition phase_after which pinned :=
    match which with ReadAttribute => Detached | CheckPresence => stage_after pinned end.
  Definition finish which pinned :=
    let p := phase_after which pinned in Snapshot p [field p].

  (* def run(test, x, keep, first, visit):
         return first(test(x, "field"), visit(x.field))
     The third local is deliberately unread. It can own the last
     outside reference to the descriptor that test encounters. *)
  Definition expression :=
    let x := Expr.Local "x" in
    let name := Expr.NameLiteral 0 in
    Expr.Call (Expr.Local "first")
      [Expr.Call (Expr.Local "test") [x;name];
       Expr.Call (Expr.Local "visit") [Expr.GetAttr x name]].
  Definition table := Pools [] read_names.
  Definition body := Body 25 ["test";"x";"keep";"first";"visit"] table
    (Expr.Return expression).
  Definition args which pinned := [function which;2;keep pinned;22;8].
  Definition code :=
    [ReadLocal 3;ReadLocal 0;ReadLocal 1;LoadNameLiteral 0;InvokeObject 2;
     ReadLocal 4;ReadLocal 1;LoadNameLiteral 0;LookupAttribute;InvokeObject 1;InvokeObject 2].
  Lemma lowered which pinned : lower_frame body (args which pinned) = Some code.
  Proof. done. Qed.

  Definition invalid (_ : list nat) (w : world) (e : nat) t := e = 7 ∧ t = w.
  Definition invoke pinned : positional world nat nat := λ f raw,
    match f,raw with
    | 10,_ => builtin_getattr (model pinned) invalid raw
    | 3,_ => BuiltinPresence.positional constants (model pinned) invalid raw
    | 22,[x;_] => succeed x
    | 8,[x] => λ w r t, r = Returned x ∧ t = observe x w
    | _,_ => reject (invalid raw)
    end.
  Definition api pinned :=
    ExpressionRuntime (λ _, impossible_effect) read (invoke pinned)
      100%Z (λ _, impossible_effect) (λ _, impossible_effect).

  Definition is_check (_ : world) f := Nat.eqb f 3.
  Definition is_read (_ : world) f := Nat.eqb f 10.
  Definition check_api pinned :=
    Hasattr.specialize strings is_check (api pinned) constants (model pinned).
  Definition fast pinned :=
    Getattr.specialize strings is_read (check_api pinned).

  Lemma check_evidence pinned :
    Hasattr.evidence strings is_check (api pinned) constants (model pinned).
  Proof. intros w f x n Hf. apply Nat.eqb_eq in Hf. by subst f. Qed.

  Lemma read_evidence pinned :
    Getattr.evidence strings is_read (check_api pinned) (model pinned) invalid.
  Proof.
    apply (Hasattr.followed_by_get _ _ _ _ _ _ _ (check_evidence pinned)).
    constructor; last done. intros w f Hf. apply Nat.eqb_eq in Hf. by subst f.
  Qed.

  Lemma both_agree pinned f raw w r t :
    Getattr.dispatch strings is_read (check_api pinned) f raw w r t <->
      call_object (api pinned) f raw w r t.
  Proof.
    eapply iff_trans; first exact (Getattr.same_call _ _ _ _ _ f raw w r t (read_evidence pinned)).
    exact (Hasattr.same_call _ _ _ _ _ (check_evidence pinned) f raw w r t).
  Qed.

  Theorem guarded which pinned w r t :
    frame_execution body (fast pinned) (args which pinned) w r t <->
    frame_execution body (api pinned) (args which pinned) w r t.
  Proof.
    exact (call_frame_iff (api pinned) _ (both_agree pinned) body (args which pinned) w r t).
  Qed.

  Lemma test_at which pinned :
    effect_at (invoke pinned (function which) [2;6]) initial
      (Returned (answer which)) (Snapshot (phase_after which pinned) []).
  Proof.
    destruct which; first exact (before []).
    exact (BuiltinPresence.read_at constants _ _ _ _ _ _ (checked_field pinned [])).
  Qed.

  Lemma second_at which pinned :
    let p := phase_after which pinned in
    effect_at (read 2 6) (Snapshot p []) (Returned (field p)) (Snapshot p []).
  Proof. intro p. apply later. by destruct which,pinned. Qed.
End WatchCall.
