From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length ContainerSize.
From SnakeEyes.Iris Require Import Contract.

Section Containers.
  Context {Σ : gFunctors} {W O H E : Type} {maximum : Z}.
  Variable view : container_view W O maximum.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  (* A concrete size getter reads the built-in payload without dispatch.
     Membership and a fully initialized payload come from the view. *)
  Definition container_size_spec kind (entry : binding Σ H (length_value maximum)) : iProp Σ :=
    (□ ∀ p o w n, ⌜view kind w o = Some n⌝ -∗ receiver p o -∗ runtime w None -∗
       run entry p (λ r, ⌜r = n⌝ ∗ receiver p o ∗ runtime w None))%I.

  Variable first : O -> effect W (length_value maximum) E.

  Lemma run_size_then_payload kind size direct p x w :
    readable_after view kind first x w ->
    unary_spec runtime receiver first size -∗ container_size_spec kind direct -∗
    receiver p x -∗ runtime w None -∗
    run size p (λ out,
      let post := unary_post runtime receiver (size_then_payload view kind first) p x w in
      match out with
      | Returned _ => run direct p (λ n, post (Returned n))
      | Raised e => post (Raised e)
      end)%I.
  Proof.
    iIntros (Hview) "Hsize #Hdirect Hp Hw".
    iApply (run_unary with "Hsize Hp Hw"). iIntros (out after Hfirst) "Hp Hw".
    destruct out as [n|e].
    - destruct (Hview _ _ Hfirst) as [length Hlen].
      iPoseProof ("Hdirect" $! p x after length with "[//] Hp Hw") as "H".
      iApply (run_wand with "H"). iIntros (r) "(-> & Hp & Hw)".
      iExists after. iFrame. iPureIntro. split; eauto.
    - iExists after. by iFrame.
  Qed.
End Containers.
