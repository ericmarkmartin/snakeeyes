From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Named Expression ExpressionMachine ExpressionLower
  ExpressionOwnership FrameControl FrameOpenTyping FrameExpression.

(* A shared stack call needs object operands. It can diverge. The open
   proof must cover every completed outcome, while the guarded linker
   establishes progress by running the actual selected implementation. *)
Definition open_invocation {W Id} (api : expression_runtime W Id) fn vs w
    (k : datum Id -> W -> Prop) (fail : Id -> W -> Prop) :=
  ∃ f xs, fn = ObjectValue f ∧ vs = ObjectValue <$> xs ∧
    (∀ x after, call_object api f xs w (Returned x) after -> k (ObjectValue x) after) ∧
    (∀ e after, call_object api f xs w (Raised e) after -> fail e after).

Lemma invoke_objects {W Id} (api : expression_runtime W Id) f xs w k fail :
  (∀ x after, call_object api f xs w (Returned x) after -> k (ObjectValue x) after) ->
  (∀ e after, call_object api f xs w (Raised e) after -> fail e after) ->
  open_invocation api (ObjectValue f) (ObjectValue <$> xs) w k fail.
Proof. intros. by exists f, xs. Qed.

Section Arguments.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Local Notation typed := (frame_typed api table locals.*2 γ heap policy).
  Local Notation emit := (emit_expression (frame_layout table locals)).
  Local Notation checked := (open_expression api table locals γ heap policy).
  Implicit Types (args : list (Expr.expression Name)) (stack : list (datum Id)) (w : W)
    (finish : list (datum Id) -> W -> Prop) (fail : Id -> W -> Prop).

  (* Actual arguments appear in source order to the continuation and
     in reverse order above the saved caller temporaries on the stack. *)
  Definition open_arguments args stack w finish fail :=
    ∀ code suffix post, emit_each emit args = Some code ->
      (∀ vs after, length vs = length args -> finish vs after ->
        typed post (rev vs ++ stack) suffix after) ->
      (∀ err after, fail err after -> post (Raised err) after) ->
      typed post stack (code ++ suffix) w.

  Lemma open_no_args stack w finish fail :
    finish [] w -> open_arguments [] stack w finish fail.
  Proof. intros Hfinish code suffix post [= <-] Hgood _. by apply (Hgood [] w). Qed.

  Lemma open_argument e args stack w finish fail :
    checked e stack w (λ v mid,
      open_arguments args (v :: stack) mid (λ vs, finish (v :: vs)) fail) fail ->
    open_arguments (e :: args) stack w finish fail.
  Proof.
    intros He code suffix post Hcode Hgood Hbad.
    apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
    rewrite -app_assoc. apply He; [done| |done].
    intros v mid Hargs. apply Hargs; [done| |done].
    intros vs after Hlen Hfinish.
    specialize (Hgood (v :: vs) after (f_equal S Hlen) Hfinish).
    by rewrite /= -app_assoc in Hgood.
  Qed.

  Lemma open_call f args stack w k fail :
    checked f stack w (λ fn mid, open_arguments args (fn :: stack) mid
      (λ vs after, open_invocation api fn vs after k fail) fail) fail ->
    checked (Expr.Call f args) stack w k fail.
  Proof.
    intros Hf code suffix post Hcode Hgood Hbad.
    apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
    apply join_code_result in Hb as (c & d & Hc & [= <-] & ->).
    rewrite -!app_assoc. apply Hf; [done| |done].
    intros fn mid Hargs. apply Hargs; [done| |done].
    intros vs after Hlen (callee & xs & -> & -> & Hnormal & Herror).
    rewrite length_fmap in Hlen. rewrite -Hlen.
    have Hstack : rev (ObjectValue <$> xs) ++ ObjectValue callee :: stack =
        request_operands callee xs stack by rewrite /request_operands fmap_cons /= -app_assoc.
    rewrite Hstack. apply frame_invoke.
    - intros x final Hrun. by apply Hgood, Hnormal.
    - intros err final Hrun. by apply Hbad, Herror.
  Qed.
End Arguments.
