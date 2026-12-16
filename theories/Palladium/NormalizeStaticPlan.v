From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression OperandSort StaticEval StaticBlock
  Normalize NormalizeState.

Section StaticPlan.
  Context `{EqDecision Name}.
  Variable nc nn : nat.
  Local Notation check := (static_bindings (Name:=temporary Name) nc nn).
  Local Notation slot := (slot_relation Name operand_sort).
  Local Notation env := (workspace Name operand_sort).

  (* Reuse the slot invariant for symbolic sorts. A generated prefix
     typechecks exactly when its source expression typechecks. *)
  Definition checks_plan {A B} (p : plan Name A) (answer : option B)
      (R : slot A B) (n : nat) (before : env) :=
    match check (statements (p n)) before, answer with
    | Some after, Some v =>
        grows n before (unused (p n)) after ∧
        R (unused (p n)) after (result_slot (p n)) v
    | None, None => True
    | _, _ => False
    end.

  Lemma checks_existing {A B} (address : A) (v : B) (R : slot A B) n before :
    R n before address v ->
    checks_plan (existing address) (Some v) R n before.
  Proof. intros H. split; [apply grows_refl|done]. Qed.

  Lemma checks_splice {A B C D} (p : plan Name A) (q : A -> plan Name C)
      (first : option B) (next : B -> option D)
      (R : slot A B) (S : slot C D) n before :
    checks_plan p first R n before ->
    (∀ mid v,
      grows n before (unused (p n)) mid ->
      R (unused (p n)) mid (result_slot (p n)) v ->
      checks_plan (q (result_slot (p n))) (next v) S (unused (p n)) mid) ->
    checks_plan (splice p q) (first ≫= next) S n before.
  Proof.
    unfold checks_plan. cbn [splice statements unused result_slot]. rewrite static_append.
    destruct (check (statements (p n)) before) as [mid|], first as [v|]; try done.
    intros [Hgrow Hv] Hq. specialize (Hq mid v Hgrow Hv). cbn [mbind option_bind].
    destruct (check _ mid), (next v); try done.
    split; last tauto. by eapply grows_trans; [exact Hgrow|apply Hq].
  Qed.

  Lemma checks_assign n before rhs answer :
    static_eval nc nn before rhs = answer ->
    checks_plan (assign rhs) answer stored n before.
  Proof.
    intros <-. unfold checks_plan. cbn [assign statements unused result_slot static_bindings].
    destruct (static_eval _ _ _ _); last done. apply fresh_stored.
  Qed.

  Lemma checks_schedule {A} (compile : A -> plan Name nat)
      (answer : A -> option operand_sort) xs n before :
    Forall (λ x, ∀ m after, grows n before m after ->
      checks_plan (compile x) (answer x) stored m after) xs ->
    checks_plan (schedule compile xs) (ExpressionSort.sort_each answer xs)
      (λ k locals, Forall2 (stored k locals)) n before.
  Proof.
    induction xs as [|x xs IH] in n,before |- *; intros H.
    - apply checks_existing. constructor.
    - inversion_clear H as [|? ? Hx Hxs].
      cbn [schedule ExpressionSort.sort_each].
      eapply checks_splice; first by apply Hx, grows_refl.
      intros mid v Hgrow Hv. eapply checks_splice.
      + apply IH. rewrite Forall_forall in Hxs. rewrite Forall_forall.
        intros y Hy m after Hmore. apply (Hxs y Hy). by eapply grows_trans.
      + intros after vs Hmore Hvs. apply checks_existing. constructor; last done.
        by eapply grows_stored.
  Qed.
End StaticPlan.
