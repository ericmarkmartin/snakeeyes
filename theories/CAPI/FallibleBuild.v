From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Result Construction FallibleBuild.
From SnakeEyes.Iris Require Import Contract FallibleBuild.
From SnakeEyes.CAPI Require Import Unary Binding Reference Ssize Status Construction CancelBuild CheckedPointer.

Local Open Scope Z_scope.

Section Build.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : construction_model W O E.
  Variable reclaim : array_kind -> O -> Z -> W -> W -> Prop.
  Variable finish : O -> W -> api_result unit E -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owns : loc -> O -> iProp Σ.
  Variable building : array_kind -> loc -> O -> list (option O) -> iProp Σ.
  Variable kind : array_kind.
  Variable items : list O.
  Variable input : iProp Σ.
  Variable success : O -> iProp Σ.
  Local Notation n := (Z.of_nat (length items)).

  Definition finish_spec w call :=
    finish_once model finish runtime owns building kind items input success w
      (int_binding status_code call).

  Definition build_result w :=
    build_post model reclaim finish runtime pointer_value owns kind items input success w.

  (* Returning the saved local on a null constructor result preserves
     its representation. The explicit return after cleanup uses NULL. *)
  Definition build_calls (call : loc -> expr) drop (Φ : val -> iProp Σ) (v : val) :=
    on_pointer (Φ v) (λ p, (WP call p {{ rc,
      (⌜val_to_Z rc i32 = Some 0⌝ ∗ Φ v) ∨
      (⌜val_to_Z rc i32 = Some (-1)⌝ ∗ WP call_ptr drop p {{ _, Φ (val_of_loc NULL_loc) }}) }})%I) v.

  Lemma wp_fallible_build make call drop iv w :
    val_to_Z iv ssize_t = Some n ->
    create_spec model runtime building kind make -∗ finish_spec w call -∗
    discard_vacant_spec reclaim runtime building kind drop -∗ input -∗ runtime w None -∗
    WP Call (Val make) [Val iv] {{ build_calls call drop (build_result w) }}.
  Proof.
    iIntros (Hv) "Hmake Hfill Hdrop Hin Hw".
    iEval (rewrite create_spec_equiv) in "Hmake".
    iPoseProof (run_fallible_build model reclaim finish runtime index_value pointer_value
      wp_if_precond owns building kind items input success (create_entry make)
      (int_binding status_code call) (projected_binding (call_ptr drop) (λ _, tt))
      iv (val_of_loc NULL_loc) w Hv (val_to_of_loc _) with
      "Hmake Hfill Hdrop Hin Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hnull|H]"; first by iLeft.
    iDestruct "H" as (p Hv') "[Ht Hcall]". iRight. iExists p. iFrame "Ht". iSplit; first done.
    iApply (wp_wand with "Hcall"). iIntros (rc) "H".
    iDestruct "H" as ([[]|e] Hr) "H"; [iLeft|iRight]; by iFrame.
  Qed.
End Build.
