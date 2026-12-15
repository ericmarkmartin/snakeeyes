From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Exception.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Indicator.
From SnakeEyes.CAPI Require Import Exception Binding.

Section Indicator.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Variable release : E -> W -> W -> Prop.

  Definition probe_entry (f : loc) : binding Σ unit val :=
    projected_binding (λ _, Call (Val f) []) id.
  Definition clear_entry (f : loc) : binding Σ unit unit :=
    projected_binding (λ _, Call (Val f) []) (λ _, tt).

  Theorem occurred_spec_equiv api :
    occurred_spec runtime exception_type api ⊣⊢
    Iris.Indicator.occurred_spec runtime exception_type pointer_value (probe_entry api).
  Proof.
    iSplit; iIntros "#Hapi !>" (w err) "Hw"; destruct err; by iApply ("Hapi" with "Hw").
  Qed.

  Theorem clear_spec_equiv api :
    clear_spec runtime release api ⊣⊢ Iris.Indicator.clear_spec runtime release (clear_entry api).
  Proof. done. Qed.

  Lemma wp_clear_probe clear probe w err :
    clear_spec runtime release clear -∗ occurred_spec runtime exception_type probe -∗
    runtime w err -∗
    WP Call (Val clear) [] {{ _, WP Call (Val probe) [] {{ v,
      ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ after, ⌜clear_effect release err w after⌝ ∗ runtime after None }} }}.
  Proof.
    rewrite clear_spec_equiv occurred_spec_equiv.
    exact (Iris.Indicator.run_clear_probe runtime exception_type pointer_value release
      (clear_entry clear) (probe_entry probe) w err).
  Qed.

  Lemma wp_restore_probe (owned : loc -> E -> iProp Σ)
      (replace : option E -> E -> W -> W -> Prop) get put probe w err :
    get_raised_spec runtime owned get -∗ set_raised_spec runtime owned replace put -∗
    occurred_spec runtime exception_type probe -∗ runtime w err -∗
    WP Call (Val get) [] {{ x, WP Call (Val put) [Val x] {{ _,
      WP Call (Val probe) [] {{ v, ⌜indicator_value exception_type w err v⌝ ∗ runtime w err }} }} }}.
  Proof.
    iIntros "Hget Hput Hprobe Hw".
    iEval (rewrite get_raised_spec_equiv) in "Hget".
    iEval (rewrite set_raised_spec_equiv) in "Hput".
    iEval (rewrite occurred_spec_equiv) in "Hprobe".
    iPoseProof (Iris.Indicator.run_restore_probe runtime exception_type pointer_value
      (Iris.Reference.optional_owned pointer_value owned) replace
      (projected_binding (λ _ : unit, Call (Val get) []) id)
      (projected_binding (λ x, Call (Val put) [Val x]) (λ _, tt))
      (probe_entry probe) w err with "Hget Hput Hprobe Hw") as "H".
    by destruct err.
  Qed.
End Indicator.
