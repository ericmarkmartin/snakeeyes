From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract Effects ObjectCall.
From SnakeEyes.CAPI Require Import Reference Binding.

Section ObjectCall.
  Context `{!refinedcG Σ}.
  Context {Arg W X O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : Arg -> X -> iProp Σ.
  Variable owned_ref : loc -> O -> iProp Σ.
  Variable call : Arg -> expr.

  Definition object_binding : binding Σ Arg (api_result O E) :=
    owned_binding pointer_value owned_ref (projected_binding call id).

  (* The argument can be a single receiver or a bundle of inputs. The
     operation determines which arguments are preserved by the call. *)
  Theorem object_call_equiv (action : X -> W -> api_result O E -> W -> Prop) :
    (□ ∀ p x w, argument p x -∗ runtime w None -∗
      WP call p {{ v, argument p x ∗ object_post runtime owned_ref (action x w) v }})%I ⊣⊢
    unary_spec runtime argument action object_binding.
  Proof.
    rewrite /object_binding owned_call_equiv.
    iSplit; iIntros "#Hapi !>" (p x w) "Hp Hw";
      iPoseProof ("Hapi" with "Hp Hw") as "Hcall";
      iApply (wp_wand with "Hcall"); iIntros (v) "[$ Hpost]".
    - by rewrite -object_post_equiv.
    - by rewrite object_post_equiv.
  Qed.

  (* The resources returned by an operation can include several loans,
     or exclude an input reference that the operation consumes. *)
  Lemma object_resources_equiv (action : W -> api_result O E -> W -> Prop) arg w
      (resources : iProp Σ) :
    WP call arg {{ v, resources ∗ object_post runtime owned_ref (action w) v }} ⊣⊢
    run_effect runtime object_binding arg action w (λ _ _, resources).
  Proof.
    iSplit; iIntros "H"; iApply (wp_wand with "H"); iIntros (v) "H".
    - iDestruct "H" as "[HR H]". iEval (rewrite object_post_equiv) in "H".
      iDestruct "H" as (out after Hout) "H".
      iEval (rewrite -result_reference_equiv) in "H".
      iDestruct "H" as "[Href Hw]". iExists out. iFrame "Href".
      iExists after. by iFrame.
    - iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after Hout) "[$ Hw]".
      rewrite object_post_equiv. iExists out, after. iSplit; first done.
      rewrite -result_reference_equiv. by iFrame.
  Qed.

  Lemma object_effect_equiv (action : W -> api_result O E -> W -> Prop) arg w :
    WP call arg {{ object_post runtime owned_ref (action w) }} ⊣⊢
    run_effect runtime object_binding arg action w (λ _ _, emp)%I.
  Proof.
    rewrite -object_resources_equiv.
    iSplit; iIntros "H"; iApply (wp_wand with "H"); iIntros (v) "H"; by rewrite bi.emp_sep.
  Qed.
End ObjectCall.
