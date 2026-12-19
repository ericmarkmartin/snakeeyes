From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects VectorArguments Evaluation
  RequiredRead RequiredResult ExtendedStages.

Section Checked.
  Context {W A O E : Type}.
  Variable m : evaluator W A O E.
  Variable missing : W -> E -> W -> Prop.

  Definition checked env params := required (eval_extended m env params) missing.
  Definition staged p (x : request O) :=
    required (ExtendedStages.evaluate (p : profile W A O E) x) missing.

  Lemma agrees env params w out t :
    staged (ExtendedStages.project m) (env,params) w out t ↔ checked env params w out t.
  Proof.
    rewrite /staged /checked. split; apply required_refines; try done;
      intros s r u; by apply ExtendedStages.agrees.
  Qed.

  Lemma success env params w x t :
    checked env params w (Returned x) t ↔
      eval_extended m env params w (Returned (Some x)) t.
  Proof. apply hit. Qed.

  (* The reporter runs after the failed reservation and after both
     tuple releases. Their finalizers can alter its input world. *)
  Lemma failure env params w e t :
    checked env params w (Raised e) t ↔
      eval_extended m env params w (Raised e) t ∨
      ∃ u,vector_keywords (arguments params) ≠ [] ∧
        eval_extended m env params w (Returned None) u ∧ missing u e t.
  Proof.
    rewrite /checked RequiredResult.error. split; intros [He|Hfail]; try by left.
    - destruct Hfail as (u & Hnull & Hreport). right. exists u. split.
      + exact (proj1 (null_without_error m env params w u Hnull)).
      + done.
    - destruct Hfail as (u & _ & Hnull & Hreport). right. by exists u.
  Qed.

  Lemma positional env params w out t :
    vector_keywords (arguments params) = [] ->
    checked env params w out t ↔
    eval_extended m env params w
      (match out with Returned x => Returned (Some x) | Raised e => Raised e end) t.
  Proof.
    intros Hempty. destruct out as [x|e]; first apply success.
    rewrite failure Hempty. split; [by intros [He|[u [Hkw _]]]; first done; exfalso;apply Hkw|by left].
  Qed.
End Checked.
