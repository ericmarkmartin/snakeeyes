From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Palladium Require Import Language Named Lowering.

Local Ltac finish_lower :=
  try match goal with r : api_result _ _ |- _ => destruct r end;
  cbn [lower_process resume bind_result bind_object try_resume];
  try (unfold branch; destruct (decide _));
  rewrite ?fmap_cons; cbn [fst snd];
  repeat match goal with H : lower _ _ _ = Some _ |- _ => rewrite H end;
  done.

Section Steps.
  Context `{EqDecision Name} {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Implicit Types (p q : named_process Name Id F) (c d : process Id F).

  (* Any chosen callback or runtime result is preserved exactly. *)
  Theorem lower_forward p σ q τ c :
    lower_process p = Some c -> named_step m p σ q τ ->
    ∃ d, transition m c σ d τ ∧ lower_process q = Some d.
  Proof.
    intros Hcode Hstep. destruct Hstep; palladium_invert_lower Hcode.
    all: try match goal with
      | Hname : fetch ?x ?env = Some _, Hidx : resolve ?x _ = Some ?i |- _ =>
          rewrite (resolve_fetch x env i Hidx) in Hname
      end.
    all: eexists; split; [econstructor; eassumption|].
    all: finish_lower.
  Qed.

  Theorem lower_backward p σ c d τ :
    lower_process p = Some c -> transition m c σ d τ ->
    ∃ q, named_step m p σ q τ ∧ lower_process q = Some d.
  Proof.
    destruct p as [xs zs body|out|xs zs e y no]; first destruct body.
    all: intros Hcode Hstep; palladium_invert_lower Hcode; inversion Hstep; subst; clear Hstep.
    all: try match goal with
      | Hidx : resolve ?x ?env.*1 = Some ?i, Hread : ?env.*2 !! ?i = Some _ |- _ =>
          rewrite -(resolve_fetch x env i Hidx) in Hread
      end.
    all: eexists; split; [econstructor; eassumption|].
    all: finish_lower.
  Qed.
End Steps.
