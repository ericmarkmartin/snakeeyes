From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Palladium Require Import Expression ExpressionEval Block Normalize NormalizeState.

Section Plan.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable mode : observation.
  Local Notation run := (evaluate_bindings (Name:=temporary Name) api table mode).
  Local Notation slot := (slot_relation Name (datum Id)).
  Local Notation env := (workspace Name (datum Id)).

  (* Relate a prefix of generated bindings to an expression evaluation,
     quantified over any successful continuation using the new slots.
     An error goes straight to the original postcondition in both. *)
  Definition implements_plan {A B} (p : plan Name A) (act : evaluation W Id B)
      (R : slot A B) (n : nat) (before : env) :=
    ∀ tail stmt w post k,
      (∀ after v u,
        grows n before (unused (p n)) after ->
        R (unused (p n)) after (result_slot (p n)) v ->
        (run stmt tail after u post <-> k v u)) ->
      (run stmt (statements (p n) ++ tail) before w post <->
        act w k (λ e, post (Raised e))).

  Lemma existing_plan {A B} (address : A) (v : B) (R : slot A B) n before :
    R n before address v ->
    implements_plan (existing address) (λ w k _, k v w) R n before.
  Proof. intros Hv tail stmt w post k Hk. apply Hk; [apply grows_refl|done]. Qed.

  Lemma splice_plan {A B C D} (p : plan Name A) (q : A -> plan Name C)
      (first : evaluation W Id B) (next : B -> evaluation W Id D)
      (R : slot A B) (S : slot C D) n before :
    implements_plan p first R n before ->
    (∀ mid v,
      grows n before (unused (p n)) mid ->
      R (unused (p n)) mid (result_slot (p n)) v ->
      implements_plan (q (result_slot (p n))) (next v) S (unused (p n)) mid) ->
    implements_plan (splice p q) (followed first next) S n before.
  Proof.
    intros Hp Hq tail stmt w post k Hk.
    cbn [splice statements result_slot unused] in Hk |- *.
    rewrite -app_assoc. unfold followed. apply Hp.
    intros mid v u Hgrow Hv. apply (Hq mid v Hgrow Hv).
    intros after x t Hmore Hx. apply Hk; last done. by eapply grows_trans.
  Qed.

  Lemma assign_plan n before rhs act :
    (∀ w k fail, evaluate api table before mode rhs w k fail <-> act w k fail) ->
    implements_plan (assign rhs) act stored n before.
  Proof.
    intros Hact tail stmt w post k Hk.
    cbn [assign statements app evaluate_bindings]. rewrite -Hact.
    apply evaluate_continues. intros v u. apply Hk; apply fresh_stored.
  Qed.

  Lemma schedule_plan {A} (compile : A -> plan Name nat)
      (act : A -> evaluation W Id (datum Id)) xs n before :
    Forall (λ x, ∀ m after, grows n before m after ->
      implements_plan (compile x) (act x) stored m after) xs ->
    implements_plan (schedule compile xs) (evaluate_all act xs)
      (λ k locals, Forall2 (stored k locals)) n before.
  Proof.
    induction xs as [|x xs IH] in n,before |- *; intros H.
    - apply existing_plan. constructor.
    - inversion_clear H as [|? ? Hx Hxs].
      cbn [schedule evaluate_all]. eapply splice_plan; first by apply Hx, grows_refl.
      intros mid v Hgrow Hv. eapply splice_plan.
      + apply IH. rewrite Forall_forall in Hxs. rewrite Forall_forall. intros y Hy m after Hmore.
        apply (Hxs y Hy). by eapply grows_trans.
      + intros after vs Hmore Hvs. apply existing_plan. constructor; last done.
        by eapply grows_stored.
  Qed.
End Plan.
