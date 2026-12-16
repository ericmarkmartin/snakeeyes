From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionRename
  Normalize NormalizeState Flow ConditionalPlan.

Section Code.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable table : pools Id.
  Variable mode : observation.
  Local Notation run := (evaluate_flow (Name:=temporary Name) api boolean table mode).
  Local Notation slot := (slot_relation Name (datum Id)).
  Local Notation env := (workspace Name (datum Id)).

  (* The result slot and number of temporaries can depend on which
     branch was taken. All older locations survive the entire prefix. *)
  Definition implements_generator {A B} (p : generator Name A) (act : evaluation W Id B)
      (R : slot A B) (n : nat) (before : env) :=
    ∀ tail w post k,
      (∀ i m after v u, grows n before m after -> R m after i v ->
        (run (tail i m) after u post <-> k v u)) ->
      (run (p n tail) before w post <-> act w k (λ e, post (Raised e))).

  Lemma keep_slot {A B} (address : A) (v : B) (R : slot A B) n before :
    R n before address v ->
    implements_generator (keep address) (λ w k _, k v w) R n before.
  Proof. intros Hv tail w post k Hk. apply Hk; [apply grows_refl|done]. Qed.

  Lemma emit_then_correct {A B C D} (p : generator Name A) (q : A -> generator Name C)
      (first : evaluation W Id B) (next : B -> evaluation W Id D)
      (R : slot A B) (S : slot C D) n before :
    implements_generator p first R n before ->
    (∀ i m mid v, grows n before m mid -> R m mid i v ->
      implements_generator (q i) (next v) S m mid) ->
    implements_generator (emit_then p q) (followed first next) S n before.
  Proof.
    intros Hp Hq tail w post k Hk. unfold emit_then, followed. apply Hp.
    intros i m mid v u Hgrow Hv. apply (Hq i m mid v Hgrow Hv).
    intros j a after x t Hmore Hx. apply Hk; last done. by eapply grows_trans.
  Qed.

  Lemma save_correct n before rhs act :
    evaluations_agree (evaluate api table before mode rhs) act ->
    implements_generator (save_fresh rhs) act stored n before.
  Proof.
    intros Hact tail w post k Hk. cbn [save_fresh evaluate_flow]. rewrite -Hact.
    apply evaluate_continues. intros v u. apply Hk; apply fresh_stored.
  Qed.

  Lemma emit_many_correct {A} (emit : A -> generator Name nat)
      (act : A -> evaluation W Id (datum Id)) xs n before :
    Forall (λ x, ∀ m after, grows n before m after ->
      implements_generator (emit x) (act x) stored m after) xs ->
    implements_generator (emit_many emit xs) (evaluate_all act xs)
      (λ k locals, Forall2 (stored k locals)) n before.
  Proof.
    induction xs as [|x xs IH] in n,before |- *; intros H.
    - apply keep_slot. constructor.
    - inversion_clear H as [|? ? Hx Hxs].
      cbn [emit_many evaluate_all]. eapply emit_then_correct; first by apply Hx, grows_refl.
      intros i m mid v Hgrow Hv. eapply emit_then_correct.
      + apply IH. rewrite Forall_forall in Hxs. rewrite Forall_forall. intros y Hy k after Hmore.
        apply (Hxs y Hy). by eapply grows_trans.
      + intros js k after vs Hmore Hvs. apply keep_slot. constructor; last done.
        by eapply grows_stored.
  Qed.
End Code.
