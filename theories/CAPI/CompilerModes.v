From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Compilation CompilerModes.
From SnakeEyes.Iris Require Import Contract Loan CompileAt CompilerModes.
From SnakeEyes.CAPI Require Import AsciiConversion Reference ObjectCall Compilation.

Definition decode v :=
  match val_to_Z v i32 with Some n => start_symbol n | None => None end.

Lemma decode_mode v kind : mode v kind -> decode v = kind.
Proof. intros (n & Hv & Hk). by rewrite /decode Hv. Qed.

Section Compiler.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable f : family W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Definition compact api := spec f runtime name mode (object_binding owned (call_compile api)).
  Definition request api flag (a : (loc * Qp) * (loc * Qp)) := call_compile api (a.1,a.2,flag).

  Lemma fixed_call api flag kind :
    mode flag kind -> compact api -∗
    unary_spec runtime (pair_resources name name) (f kind)
      (object_binding owned (request api flag)).
  Proof.
    intros Hv. exact (use_mode f runtime name mode (object_binding owned (call_compile api))
      flag kind Hv).
  Qed.

  Lemma wp_selected api flag kind p q source file w :
    mode flag kind -> compact api -∗ name p source -∗ name q file -∗ runtime w None -∗
    WP call_compile api (p,q,flag) {{ v,(name p source ∗ name q file) ∗
      object_post runtime owned (f kind (source,file) w) v }}.
  Proof.
    iIntros (Hv) "Hapi Hp Hq Hw". rewrite object_resources_equiv.
    iPoseProof (fixed_call api flag kind Hv with "Hapi") as "#H".
    iApply ("H" $! (p,q) (source,file) w with "[Hp Hq] Hw"). by iFrame.
  Qed.
End Compiler.

Section Projection.
  Context `{!refinedcG Σ}.
  Context {W O A E T : Type}.
  Variable m : compiler W A O E T.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Theorem compile_equiv api :
    compile_api m runtime owned api ⊣⊢ compact (project m) runtime owned api.
  Proof. apply CompilerModes.projection. Qed.
End Projection.
