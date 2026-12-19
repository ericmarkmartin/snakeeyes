From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text.
From SnakeEyes.CAPI Require Import Text.
From SnakeEyes.CPython Require Import UnicodeCompareStorage.

Section API.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  (* A representation can lend the rows from a common world, including
     one shared flags field when the arguments use the same type. *)
  Definition uo_inputs e links :=
    (□ ∀ p q x y s t w, ⌜string_view model w x s⌝ -∗ ⌜string_view model w y t⌝ -∗
       receiver p x -∗ receiver q y -∗ runtime w None -∗
       ∃ R P, uo_operands e links p q s t R P ∗ R ∗ P ∗
         (R -∗ P -∗ receiver p x ∗ receiver q y ∗ runtime w None))%I.

  (* A negative comparison is successful. The clear indicator is
     restored even when the result happens to be the error sentinel. *)
  Theorem wp_compare_api api f e links :
    uo_program api f e -∗ uo_libraries e -∗ uo_inputs e links -∗
    text_binary_spec model runtime receiver owned_ref CompareText api.
  Proof.
    iIntros "#Hcode #Hlib #Hinputs !>" (p q x y s t w) "[Hp %Hx] [Hq %Hy] Hw".
    iDestruct ("Hinputs" $! p q x y s t w with "[] [] Hp Hq Hw") as
      (R P) "(Hops & HR & HP & Hclose)"; [done|done|].
    iPoseProof (wp_compare_storage with "Hcode Hlib Hops HR HP") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & HR & HP)".
    iDestruct ("Hclose" with "HR HP") as "(Hp & Hq & Hw)".
    iExists (Returned (compare_text s t)). iSplit; first done.
    iExists w. iSplit; first done. by iFrame.
  Qed.
End API.
