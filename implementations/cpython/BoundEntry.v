From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Ternary.
From SnakeEyes.CPython Require Import Thread VectorFields VectorDictFrame MakeTpCallFrame
  PrependCopy BoundCallCode BoundCallFrame BoundVectorLoan BoundVector BoundCall BoundPublic.

Section Entry.
  Context `{!refinedcG Σ}.
  Variable env : vector_symbols.
  Variable mt : mt_symbols.
  Variable dict : dict_symbols.
  Variable vector api size : loc.

  Definition bc_code :=
    (bc_entries mt dict vector env api ∗ bc_vector_entries mt dict vector size)%I.

  (* The array loan can come from the same runtime as the field loan.
     In particular, the callable and an argument may alias. *)
  Lemma wp_bound_call t p a fn info (Φ : val -> iProp Σ) :
    bc_code -∗ vector_fields p (Some fn) info -∗
    (vector_fields p (Some fn) info -∗ ∃ q xs,
      pp_tuple a q xs ∗ bc_direct (fn_loc fn) p a q xs Φ) -∗
    WP bc_call api t p a NULL_loc {{ Φ }}.
  Proof.
    iIntros "[Hentries Hcode] Hfields Hrun".
    iApply (wp__PyObject_Call with "Hentries").
    iExists (Some fn), info. iFrame "Hfields". iIntros "Hfields".
    iDestruct ("Hrun" with "Hfields") as (q xs) "[Htuple Hdirect]".
    by iApply (wp__PyVectorcall_Call with "Hcode Htuple Hdirect").
  Qed.

  Definition bc_public get (client : loc) :=
    (fntbl_entry client (impl_PyObject_Call api get) ∗ bc_code)%I.

  Theorem wp_bound_public {W E} (runtime : W -> option E -> iProp Σ)
      get client t w p a (Φ : val -> iProp Σ) :
    bc_public get client -∗ thread_get runtime get t -∗ runtime w None -∗
    (runtime w None -∗ ∃ fn info, vector_fields p (Some fn) info ∗
      (vector_fields p (Some fn) info -∗ ∃ q xs,
        pp_tuple a q xs ∗ bc_direct (fn_loc fn) p a q xs Φ)) -∗
    WP call_three client p (val_of_loc a) NULL_loc {{ Φ }}.
  Proof.
    iIntros "[Hentry Hcode] Hget Hw Hrun".
    iApply (wp_PyObject_Call with "Hentry Hget Hw").
    iIntros "Hw". iDestruct ("Hrun" with "Hw") as (fn info) "[Hfields Hclose]".
    by iApply (wp_bound_call with "Hcode Hfields Hclose").
  Qed.
End Entry.
