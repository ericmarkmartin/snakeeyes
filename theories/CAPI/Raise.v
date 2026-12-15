From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Raise.
From SnakeEyes.CAPI Require Import Exception Binding.

Section Raise.
  Context `{!refinedcG Σ}.
  Context {W E Arg Input : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument restored : Arg -> Input -> iProp Σ.
  Variable raise : Input -> W -> E -> W -> Prop.
  Variable owned : loc -> E -> iProp Σ.
  Variable call : Arg -> expr.

  Definition null_binding : binding Σ Arg unit :=
    caesium_binding call (λ v _, val_to_loc v = Some NULL_loc).

  Lemma wp_capture_pending take p x w :
    raise_spec runtime argument restored raise null_binding -∗
    get_raised_spec runtime owned take -∗ argument p x -∗ runtime w None -∗
    WP call p {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗
      WP Call (Val take) [] {{ capture_post runtime restored raise (exception_reference owned) p x w }} }}.
  Proof.
    iIntros "Hentry Htake Hp Hw". iEval (rewrite get_raised_spec_equiv) in "Htake".
    iPoseProof (run_capture runtime argument restored raise
      (Iris.Reference.optional_owned pointer_value owned) null_binding
      (projected_binding (λ _ : unit, Call (Val take) []) id) p x w
      with "Hentry Htake Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H". iDestruct "H" as (u) "[$ $]".
  Qed.
End Raise.
