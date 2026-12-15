From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text FrameScopes Evaluation Compilation.
From SnakeEyes.Iris Require Import Contract Compilation.
From SnakeEyes.CAPI Require Import Unary CString Reference Binding ObjectCall AsciiConversion Evaluation.

Definition start_symbol (n : Z) :=
  match n with
  | 256 => Some Interactive
  | 257 => Some ModuleInput
  | 258 => Some Expression
  | 345 => Some Signature
  | _ => None
  end.

Definition mode v kind :=
  exists n, val_to_Z v i32 = Some n /\ start_symbol n = kind.

Definition call_compile (api : loc) (arg : (loc * Qp) * (loc * Qp) * val) :=
  Call (Val api) [Val arg.1.1.1; Val arg.1.2.1; Val arg.2].

Section Compilation.
  Context `{!refinedcG Σ}.
  Context {W A O E T : Type}.
  Variable m : compiler W A O E T.
  Let ev := evaluator_model m.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition compile_api (api : loc) :=
    compile_spec m runtime name mode (object_binding owned (call_compile api)).

  Definition loan := borrow_code receiver owned wp_if_precond.
  Definition completed := executed m runtime name receiver owned pointer_value.

  Definition started (evaluate drop : loc) p q h source filename g w v : iProp Σ :=
    (∃ code, ⌜val_to_loc v = Some code⌝ ∗ wp_if_precond code ∗
       ((⌜code = NULL_loc⌝ ∗ completed p q h source filename g w (val_of_loc NULL_loc)) ∨
        (⌜code.2 <> 0⌝ ∗ WP call_eval evaluate (code,h,NULL_loc) {{ r,
          ⌜∃ loc, val_to_loc r = Some loc⌝ ∗
          WP call_ptr drop code {{ _, completed p q h source filename g w r }} }})))%I.

  Lemma wp_expression make evaluate drop p q h source filename g w :
    globals_ready m source filename g w ->
    compile_api make -∗ eval_api ev runtime receiver owned evaluate -∗
    decref_spec runtime owned (release (frames ev)) drop -∗ loan -∗
    name p source -∗ name q filename -∗ receiver h g -∗ runtime w None -∗
    WP call_compile make (p,q,i2v 258 i32) {{ started evaluate drop p q h source filename g w }}.
  Proof.
    iIntros (Hready) "Hmake Heval Hdrop Hloan Hp Hq Hg Hw".
    have Hmode : mode (i2v 258 i32) (Some Expression) by exists 258.
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_expression m runtime name mode receiver owned pointer_value
      wp_if_precond (live_argument receiver)
      (projected_binding (call_compile make) id) (projected_binding (call_eval evaluate) id)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      p q h (i2v 258 i32) NULL_loc source filename g w Hmode Hready
      with "Hmake Heval Hdrop Hloan [] Hp Hq Hg Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "[[%Hv Hnull]|H]".
    - iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iLeft. iSplit; first done. iApply "Hnull". iPureIntro. apply val_to_of_loc.
    - iDestruct "H" as (code [Hv Hnz]) "[Ht H]".
      iExists code. iFrame "Ht". iSplit; first done. iRight. iSplit; first done.
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
      iApply (wp_wand with "H"). iIntros (r) "[%Hr $]".
      iPureIntro. destruct Hr as [[k|] Hr]; [exists k; exact (proj1 Hr)|by exists NULL_loc].
  Qed.
End Compilation.
