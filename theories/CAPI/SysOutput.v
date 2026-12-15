From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringFormat SysOutput.
From SnakeEyes.Iris Require Import Contract SysOutput.
From SnakeEyes.CAPI Require Import Binary Binding AsciiConversion.

Section Output.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable m : output_model W O E.
  Variable runtime : W -> option E -> iProp Σ.

  Definition entry api : binding Σ ((loc * Qp) * (loc * Qp)) unit :=
    projected_binding (λ a, call_pair api a.1.1 a.2.1) (λ _, tt).

  Definition output_api which channel api :=
    spec m runtime name which channel (entry api).

  Lemma wp_mirror_calls first next p q fmt pat arg w saved :
    parse fmt = Some pat ->
    output_api Write Stdout first -∗ output_api Format Stderr next -∗
    name p fmt -∗ name q arg -∗ runtime w saved -∗
    WP call_pair first p.1 q.1 {{ _, WP call_pair next p.1 q.1
      {{ _, paired_post m runtime name p q fmt pat arg w saved }} }}.
  Proof. apply (run_mirror m runtime name (entry first) (entry next)). Qed.
End Output.
