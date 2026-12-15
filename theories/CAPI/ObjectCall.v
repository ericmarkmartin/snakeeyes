From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract ObjectCall.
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
End ObjectCall.
