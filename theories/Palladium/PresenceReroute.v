From Stdlib Require Import String PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Text Result Effects EffectTrace Interop Lookup
  FilteredLookup OptionalStatus BuiltinHasattr.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame CallAgreement HasattrGuard GetterHeap PresenceGraph PresenceLookup
  PresenceProgram PresenceFailure PresenceResume.

(* def run(test, x, name, first, visit):
       return first(test(x, name), visit(x.field))

   The receiver initially uses the Relay attribute slot. This slot
   calls its name as an object, before any conversion to plain text.
   That call replaces the class field and restores generic lookup
   before raising. The instance still owns its original field. *)
Module NameSlot.
  Import Watched WatchCall FailedRead.
  Local Open Scope string_scope.
  Local Open Scope nat_scope.

  Definition body := Body 25 ["test";"x";"name";"first";"visit"] table
    (Expr.Return (Expr.Call (Expr.Local "first")
      [Expr.Call (Expr.Local "test") [Expr.Local "x";Expr.Local "name"];
       Expr.Call (Expr.Local "visit") [Expr.GetAttr (Expr.Local "x") (Expr.NameLiteral 0)]])).
  Definition arguments := args CheckPresence true.
  Definition prefix := [ReadLocal 3;ReadLocal 0;ReadLocal 1;ReadLocal 2].
  Definition code := (prefix ++ [InvokeObject 2] ++ PresenceResume.suffix)%list.
  Lemma lowered : lower_frame body arguments = Some code.
  Proof. done. Qed.

  (* The dynamic name is a str subclass, identity 14. The compiler's
     ordinary string literal has identity 6. Their text is identical. *)
  Definition names : text_model world nat nat := {|
    payload := λ w x, if Nat.eqb x 14 then Some read_key else payload strings w x;
    exact_string := exact_string strings;
    utf8_cache := λ _ _, None;
    utf8_cache_plain := ltac:(intros; discriminate);
    make_text := λ _ _ _ _, False;
    fail_text := λ _ _ _ _, False;
    xid_start := λ _, false;
    xid_continue := λ _, false
  |}.

  Example same_text w :
    payload names w 14 = Some read_key ∧ payload names w 6 = Some read_key ∧
    exact_string names w 14 = false ∧ exact_string names w 6 = true.
  Proof. done. Qed.

  Definition callback why : positional world nat nat := λ n xs w r t,
    n = 14 ∧ xs = [] ∧ stage w = Attached ∧
    r = Raised (error why) ∧ t = advance Detached w.

  Definition read why x n : effect world nat nat := λ w,
    match stage w with
    | Attached => λ r t, x = 2 ∧ callback why n [] w r t
    | _ => FieldTest.read x n w
    end.

  Definition model why : lookup_model world nat nat := {|
    get := λ kind, match kind with Attribute => read why | Item => λ _ _ _ _ _, False end;
    direct_lookup := λ _ _ _, None;
    is_missing := is_missing (FieldTest.model true);
    clear_missing := clear_missing (FieldTest.model true);
    discard_value := discard_value (FieldTest.model true);
    report := report (FieldTest.model true)
  |}.

  Definition invoke why : positional world nat nat := λ f,
    if Nat.eqb f 3 then BuiltinPresence.positional constants (model why) invalid
    else if Nat.eqb f 14 then callback why f else WatchCall.invoke true f.
  Definition api why :=
    ExpressionRuntime (λ _, impossible_effect) (read why) (invoke why)
      100%Z (λ _, impossible_effect) (λ _, impossible_effect).
  Definition fast why :=
    Hasattr.specialize names is_check (api why) constants (model why).

  Lemma calls_name why r t :
    get (model why) Attribute 2 14 initial r t <->
      call_object (api why) 14 [] initial r t.
  Proof. change (2 = 2 ∧ callback why 14 [] initial r t <-> callback why 14 [] initial r t).
    naive_solver. Qed.

  Lemma first_read why :
    effect_at (read why 2 14) initial (Raised (error why)) changed.
  Proof.
    intros r t.
    change ((2 = 2 ∧ 14 = 14 ∧ ([] : list nat) = [] ∧ Attached = Attached ∧
      r = Raised (error why) ∧ t = changed) <-> r = Raised (error why) ∧ t = changed).
    naive_solver.
  Qed.

  Lemma optional why :
    effect_at (optional_lookup (model why) Attribute 2 14) initial (raw why) changed.
  Proof.
    destruct why.
    - eapply optional_slot_missing; [done|exact (first_read MissingField)|done|done].
    - eapply optional_slot_error; [done|exact (first_read OtherFailure)|done].
  Qed.

  Lemma test_at why :
    effect_at (invoke why 3 [2;14]) initial (result why) changed.
  Proof.
    apply (BuiltinPresence.read_at constants (model why) 2 14 initial (presence_result (raw why))).
    eapply BuiltinPresence.checked_at; first exact (optional why).
    by destruct why.
  Qed.

  Lemma later why :
    effect_at (read why 2 6) changed (Returned 13) changed.
  Proof. exact (FieldTest.later changed ltac:(done)). Qed.

  Lemma evidence why :
    Hasattr.evidence names is_check (api why) constants (model why).
  Proof. intros w f x n Hf. apply Nat.eqb_eq in Hf. by subst f. Qed.

  Lemma guarded why w r t :
    frame_execution body (fast why) arguments w r t <->
    frame_execution body (api why) arguments w r t.
  Proof.
    exact (call_frame_iff (api why) _ (Hasattr.same_call _ _ _ _ _ (evidence why))
      body arguments w r t).
  Qed.
End NameSlot.
