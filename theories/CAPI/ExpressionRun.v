From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result FrameScopes Evaluation Compilation ExpressionRun.
From SnakeEyes.Iris Require Import Contract Loan GuardedUnary CompileAt ExpressionRun.
From SnakeEyes.CAPI Require Import Unary CString Reference Binding ObjectCall WithTemporary
  AsciiConversion Evaluation Compilation.

Definition request api (a : (loc * Qp) * (loc * Qp)) :=
  call_compile api (a.1,a.2,i2v 258 i32).
Definition invoke api (a : loc * loc) := call_eval api (a,NULL_loc).

Section Expression.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable p : profile W O E.
  Variable valid : W -> O * O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition make_api api :=
    unary_spec runtime (pair_resources name name) (make p) (object_binding owned (request api)).
  Definition evaluate_api api :=
    guarded_unary runtime (pair_resources receiver receiver) valid (evaluate p)
      (object_binding owned (invoke api)).
  Definition post := ExpressionRun.post p runtime name receiver owned pointer_value.

  Lemma wp_start compile eval drop s q h a g w :
    ready p valid a g w ->
    make_api compile -∗ evaluate_api eval -∗
    decref_spec runtime owned (release_code p) drop -∗ loan receiver owned -∗
    name s a.1 -∗ name q a.2 -∗ receiver h g -∗ runtime w None -∗
    WP request compile (s,q) {{ temporary_steps (λ code,invoke eval (code,h))
      drop (post s q h a g w) }}.
  Proof.
    iIntros (Hready) "Hmake Heval Hdrop Hloan Hs Hq Hg Hw".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    by iApply (ExpressionRun.run_expression p valid runtime name receiver owned pointer_value
      wp_if_precond (projected_binding (request compile) id) (projected_binding (invoke eval) id)
      (projected_binding (λ v,Call (Val drop) [Val v]) (λ _,tt))
      s q h a g w Hready with "Hmake Heval Hdrop Hloan Hs Hq Hg Hw").
  Qed.
End Expression.

Section Projection.
  Context `{!refinedcG Σ}.
  Context {W A O E T : Type}.
  Variable m : compiler W A O E T.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation ev := (evaluator_model m).
  Local Notation p := (ExpressionRun.project m).

  Lemma make_projection api :
    compile_api m runtime owned api -∗ make_api p runtime owned api.
  Proof.
    have Hflag : mode (i2v 258 i32) (Some Expression) by exists 258.
    exact (CompileAt.select m runtime name mode (object_binding owned (call_compile api))
      _ _ Hflag).
  Qed.

  Lemma evaluate_projection api :
    eval_api ev runtime receiver owned api -∗
    evaluate_api p (valid_defaults ev) runtime receiver owned api.
  Proof.
    have Hnull : ⊢ live_argument receiver NULL_loc None by iPureIntro.
    exact (at_defaults ev runtime receiver (live_argument receiver) NULL_loc
      (object_binding owned (call_eval api)) Hnull).
  Qed.

  Lemma post_exact s q h source file g w v :
    post p runtime receiver owned s q h (source,file) g w v ⊣⊢
    completed m runtime receiver owned s q h source file g w v.
  Proof. reflexivity. Qed.
End Projection.
