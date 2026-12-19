From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement
  VectorArguments Evaluation ProductDrop ExtendLoan EvalStages EvalInvocation
  ExtendedVector ExtendedStages.

Section Compatibility.
  Context {W A O E : Type}.
  Variable p q : profile W A O E.
  Local Notation v := (vectors p).
  Local Notation w := (vectors q).
  Local Notation f := (functions p).
  Local Notation g := (functions q).

  (* Only the combined placement step is observable. An implementation
     may fuse reservation and filling while matching both exits. *)
  Record compatible := {
    defaults_ok : ∀ ds,refines (make_tuple p ds) (make_tuple q ds);
    lookup_ok : ∀ d,refines (locate p d) (locate q d);
    names_ok : ∀ n,refines (create v n) (create w n);
    placement_ok : ∀ a n,refines (place v a n) (place w a n);
    function_ok : ∀ d,refines (build f d) (build g d);
    prepare_ok : ∀ a,refines (initialize f a) (initialize g a);
    dispatch_ok : ∀ a,refines (dispatch f a) (dispatch g a);
    release_ok : subrelease (release v) (release w);
    free_ok : subrelease (free_live v) (free_live w)
  }.

  Variable Hc : compatible.

  Lemma refine_invocation a names :
    refines (call p a names) (call q a names).
  Proof.
    apply refines_chain; first apply (function_ok Hc).
    intros fn. apply refines_cleanup; first apply (release_ok Hc).
    apply refines_chain; [apply (prepare_ok Hc)|apply (dispatch_ok Hc)].
  Qed.

  Lemma refine_present a names :
    refines (present (call p a names)) (present (call q a names)).
  Proof. apply refines_chain; [apply refine_invocation|intros;apply refines_same]. Qed.

  Lemma refine_branch a : refines (branch p a) (branch q a).
  Proof.
    rewrite /branch. destruct (vector_keywords (vector_for a)); first apply refine_present.
    apply refines_chain.
    - apply refines_extend.
      + apply (release_ok Hc).
      + apply (names_ok Hc).
      + apply (placement_ok Hc).
    - intros [n cap]. apply refines_cleanup.
      + apply sub_pair; [apply (release_ok Hc)|apply sub_optional,(free_ok Hc)].
      + destruct cap; [apply refine_present|apply refines_same].
  Qed.

  Theorem refine x : refines (evaluate p x) (evaluate q x).
  Proof.
    apply refines_chain; first apply (defaults_ok Hc).
    intros defs. apply refines_cleanup; first apply (release_ok Hc).
    apply refines_chain; [apply (lookup_ok Hc)|intros;apply refine_branch].
  Qed.

  Definition ordinary (r : profile W A O E) :=
    EvalInvocation.ordinary (functions r) (release (vectors r)) (locate r).

  (* The simple invocation needs just this subset of the same services. *)
  Lemma ordinary_ok : EvalStages.compatible (ordinary p) (ordinary q).
  Proof.
    constructor.
    - apply (lookup_ok Hc).
    - intros env b. apply (function_ok Hc).
    - intros env fn. apply (prepare_ok Hc).
    - apply (dispatch_ok Hc).
    - apply (release_ok Hc).
  Qed.
End Compatibility.
