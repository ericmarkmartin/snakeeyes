From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Text FrameScopes Evaluation
  Compilation CompilerStages CompilerProgram CompilerModes CompilerSurface EvalStages
  EvalProgram EvalSurface ExpressionRun ExpressionStages ExpressionProgram.

(* The public compiler and evaluator must agree on the code layout
   and the release service. The frame scopes are supplied by the
   surrounding interpreter. *)
Record services (S A Id T : Type) := Services {
  compiler_ops : CompilerModes.callbacks S Id T;
  evaluator_ops : EvalProgram.callbacks S A Id;
  shape_of : S -> Id -> option shape;
  dictionary : S -> Id -> Prop;
  mapping : S -> Id -> Prop;
  chars : S -> Id -> option text;
  filename : S -> Id -> option text;
  source_of : T -> text
}.
Arguments Services {S A Id T} _ _ _ _ _ _ _ _.
Arguments compiler_ops {S A Id T} _.
Arguments evaluator_ops {S A Id T} _.
Arguments shape_of {S A Id T} _.
Arguments dictionary {S A Id T} _.
Arguments mapping {S A Id T} _.
Arguments chars {S A Id T} _.
Arguments filename {S A Id T} _.
Arguments source_of {S A Id T} _.

Section Surface.
  Context {S A T : Type} `{Countable Id}.
  Variable svc : services S A Id T.
  Variable sc : scopes S A Id Id.
  Local Notation c := (compiler_ops svc).
  Local Notation e := (evaluator_ops svc).

  Definition selected := CompilerModes.select c (Some Expression).
  Definition engine := EvalSurface.model e sc (shape_of svc) (dictionary svc) (mapping svc).
  Definition model := CompilerSurface.model c engine (chars svc) (filename svc) (source_of svc).
  Definition matches := CompilerSurface.matches c engine (chars svc) (source_of svc).
  Definition certified := CompilerSurface.certified c engine (chars svc) (filename svc) (source_of svc).
  Definition stages := ExpressionProgram.public selected e.
  Definition run := ExpressionProgram.run selected e.
  Local Notation public := (ExpressionRun.project model).
  Hypothesis Hfit : matches.

  Lemma backward : ExpressionRun.compatible public stages.
  Proof.
    constructor.
    - exact (CompilerSurface.reflect c engine (chars svc) (filename svc) (source_of svc)
        Hfit (Some Expression)).
    - intros pair s out t Hstep. by apply (proj1 (EvalSurface.exact e sc (shape_of svc)
        (dictionary svc) (mapping svc) _ _ _ _)).
    - by intros obj err s t.
  Qed.

  Hypothesis Hfields : certified.

  Lemma forward : ExpressionRun.compatible stages public.
  Proof.
    exact (ExpressionStages.specialize _ _ model
      (CompilerSurface.forward c engine (chars svc) (filename svc) (source_of svc) Hfit Expression)
      (Hfields Expression ltac:(discriminate))
      (EvalSurface.forward e sc (shape_of svc) (dictionary svc) (mapping svc))).
  Qed.

  Lemma compiler_exact a :
    implements (make public a) (CompilerProgram.run selected a).
  Proof.
    exact (CompilerSurface.exact c engine (chars svc) (filename svc) (source_of svc)
      Hfit (Some Expression) a Hfields).
  Qed.

  Definition prepared a g s := ∀ co t,
    CompilerProgram.run selected a s = (Returned co,t) ->
    dictionary svc t g ∧ mapping svc t g.

  Theorem admission a g s :
    ready public (valid_defaults engine) a g s ↔ prepared a g s.
  Proof.
    destruct a as [raw path]. rewrite ready_exact. split.
    - intros Hr co t Hc. apply (Hr co t). apply (compiler_exact (raw,path) s). by rewrite Hc.
    - intros Hr co t Hc. apply (Hr co t).
      apply (compiler_exact (raw,path) s) in Hc as [-> ->]. by apply surjective_pairing.
  Qed.

  Theorem run_ok a g : implements (ExpressionRun.execute public a g) (run a g).
  Proof.
    intros s out t. split.
    - intros Hstep. apply (proj1 (ExpressionProgram.run_ok selected e a g s out t)).
      exact (ExpressionRun.refine _ _ a g backward s out t Hstep).
    - intros Hstep. apply (ExpressionRun.refine _ _ a g forward).
      exact (proj2 (ExpressionProgram.run_ok selected e a g s out t) Hstep).
  Qed.
End Surface.
