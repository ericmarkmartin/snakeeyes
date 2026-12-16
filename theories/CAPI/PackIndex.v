From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed PackIndex.
From SnakeEyes.Iris Require Import Contract Temporary PackIndex.
From SnakeEyes.CAPI Require Import Unary Stack Reference Binding ObjectCall Indexed
  Ssize Array OptionalObject WithTemporary TemporaryIndex.

Section Project.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable table : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable keep : iProp Σ.
  Variable first : effect W O E.
  Variable items : list O.

  Theorem wp_project client make get retain drop p i n w :
    index_value i n -> reveals table first items w ->
    fntbl_entry client (index_temporary_using (Some retain) make get drop) -∗
    WP call_ptr make p {{ v, keep ∗ object_post runtime owned (first w) v }} -∗
    array_read_spec table runtime receiver owned live address TupleBorrow get -∗
    xnewref_spec runtime owned live address retain -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    WP call_index client p i {{ v,
      keep ∗ object_post runtime owned (project table first release items n w) v }}.
  Proof.
    iIntros (Hi Hvisible) "Hfn Hmake Hget Hretain Hdrop Hloan".
    iEval (rewrite (object_resources_equiv runtime owned (call_ptr make) first p w keep)) in "Hmake".
    iEval (rewrite array_read_spec_equiv) in "Hget".
    iPoseProof (promote_borrow with "Hretain") as "Hretain".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_projection table runtime receiver owned index_value pointer_value
      wp_if_precond live address release keep first items
      (projected_binding (call_ptr make) id)
      (projected_binding (array_read_call get) id) (promotion_entry retain)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      p i n w Hi Hvisible with "Hmake Hget Hretain Hdrop Hloan") as "H".
    iPoseProof (wp_index_temporary_using (Some retain) client make get drop p i n
      (post table runtime owned pointer_value release keep first items n w) Hi
      with "Hfn [H]") as "Hcall".
    - iApply (wp_wand with "H"). iIntros (v) "[H|H]"; first by iLeft.
      iDestruct "H" as (h Hv) "[Ht H]". iRight. iExists h. iFrame "Ht".
      iSplit; first done. iApply wp_call_bind. iApply @wp_value. done.
    - iApply (wp_wand with "Hcall"). iIntros (v) "[$ H]". by rewrite object_post_equiv.
  Qed.
End Project.
