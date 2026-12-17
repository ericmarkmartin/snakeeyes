From Stdlib Require Import String ZArith PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Lookup Attributes Interop
  CallStack Participants CallExecution NativeExamples.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame
  FrameControl FrameSteps StackProgram ParticipantSum TailService GetattrService
  SavedGlobalModel GetterHeap GetterModel GetterProgram DoubleRead.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Module Eager.
  (* def outer(read, x, key, make):
         return read(x, key, make(x, "field"))

     Both function values are positional arguments. The two slots
     can hold the same callable. In particular, the first request
     can be the two-argument form of the outer three-argument call. *)
  Definition compute := Expr.Call (Expr.Local "make") [Expr.Local "x";Expr.NameLiteral 0].
  Definition expression := Expr.Call (Expr.Local "read")
    [Expr.Local "x";Expr.Local "key";compute].
  Definition bodies k :=
    match k with
    | Reads.Both => Body 25 ["read";"x";"key";"make"] Reads.table (Expr.Return expression)
    | _ => Reads.bodies true k
    end.
  Definition count k := List.length (formals (bodies k)).
  Definition lowered k :=
    match k with
    | Reads.Both => [ReadLocal 0;ReadLocal 1;ReadLocal 2;ReadLocal 3;ReadLocal 1;
        LoadNameLiteral 0;InvokeObject 2;InvokeObject 3]
    | _ => Reads.lowered true k
    end.
  Lemma checked k xs :
    List.length xs = count k -> lower_frame (bodies k) xs = Some (lowered k).
  Proof. intros H. rewrite /lower_frame H. by destruct k. Qed.

  (* A getter can raise a distinguished AttributeError (15) or
     another exception (7). Both outcomes follow the same class
     update. Invalid names always report a non-matching error. *)
  Inductive failure := Absent | Other.
  Definition fault kind := match kind with Absent => 15 | Other => 7 end.
  Definition classify kind (r : api_result nat nat) :=
    match r with Raised 7 => Raised (fault kind) | _ => r end.
  Definition resolve_target kind name : effect access_state nat nat := λ w r t,
    ∃ value, access_target name w value t ∧ r = classify kind value.
  Definition answer kind w := classify kind (access_answer 8 w).

  Lemma target_at kind w : effect_at (resolve_target kind 12) w (answer kind w) Replaced.
  Proof.
    intros r t. split.
    - intros (v & Hrun & ->). apply access_target_at in Hrun as [-> ->]. done.
    - intros [-> ->]. exists (access_answer 8 w). split; last done. by apply access_target_at.
  Qed.

  Definition api kind := ExpressionRuntime (resolve_target kind) (λ _ _, impossible_effect)
    (λ _ _, impossible_effect) 1000%Z (λ _, impossible_effect) (λ _, impossible_effect).
  Definition reader (_ : access_state) := 3.
  Definition missing e := Nat.eqb e 15.
  Definition clear (_ : nat) (w t : access_state) := t = w.
  Definition arity (_ : list nat) (w : access_state) (e : nat) t := e = 7 ∧ t = w.
  Definition builtin := AttrService.service reader missing clear arity.
  Definition labels := (Reads.frame + (unit + unit))%type.
  Definition dispatch f (xs : list nat) (_ : access_state) : destination labels callback :=
    match Reads.identify f with
    | Some key => if Nat.eqb (List.length xs) (count key) then PythonFrame (inl key) else OtherEntry
    | None =>
      if Nat.eqb f 10 then PythonFrame (inr (inr tt)) else
      if Nat.eqb f 3 then PythonFrame (inr (inl tt)) else
      if (Nat.eqb f 8 && Nat.eqb (List.length xs) 1)%bool then NativeEntry Echo else OtherEntry
    end.
  Lemma required f xs w k :
    dispatch f xs w = PythonFrame (inl k) -> List.length xs = count k.
  Proof.
    unfold dispatch. destruct (Reads.identify f) as [key|].
    - destruct (Nat.eqb _ _) eqn:H; last done. intros [= <-]. by apply Nat.eqb_eq.
    - by destruct (Nat.eqb f 10), (Nat.eqb f 3), (Nat.eqb f 8 && Nat.eqb (List.length xs) 1)%bool.
  Qed.
  Lemma unary f xs w k : dispatch f xs w = NativeEntry k -> ∃ x, xs = [x].
  Proof.
    unfold dispatch. destruct (Reads.identify f) as [key|].
    - by destruct (Nat.eqb _ _).
    - destruct (Nat.eqb f 10), (Nat.eqb f 3), (Nat.eqb f 8);
        destruct xs as [|x [|y ys]]; try done; eauto.
  Qed.

  Definition frames kind := frame_participant (api kind) bodies.
  Definition services := participant_sum access_service builtin.
  Definition host kind := participant_sum (frames kind) services.
  Definition stack kind := mixed dispatch (host kind) access_native.
  Definition semantics kind := stack_semantics (stack kind).
  Definition calls kind := call (semantics kind).
  Definition active kind := replace_calls (api kind) (calls kind).
  Definition pair kind := generic_get (access_attrs (calls kind)).
  Definition lookup kind : lookup_model access_state nat nat := {|
    get := λ k, match k with Attribute => pair kind | Item => λ _ _, impossible_effect end;
    direct_lookup := λ _ _ _, None;
    is_missing := λ k e, match k with Attribute => missing e | Item => false end;
    clear_missing := clear;
    discard_value := λ _ _ _, False;
    report := λ _ _ _, False
  |}.
End Eager.
