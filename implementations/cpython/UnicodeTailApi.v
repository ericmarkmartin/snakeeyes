From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text.
From SnakeEyes.CAPI Require Import Text.
From SnakeEyes.CPython Require Import MemCompare UnicodeTailStorage UnicodeTailFrame.

Section API.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* An implementation relation need only lend typed physical rows
     for the two visible strings. There is no postcondition about
     matching, no allocation token and no observer invocation. *)
  Definition ut_inputs e links :=
    (□ ∀ p q x y s t w, ⌜string_view model w x s⌝ -∗ ⌜string_view model w y t⌝ -∗
       receiver p x -∗ receiver q y -∗ runtime w None -∗
       ∃ R P, ut_operands e links p q s t R P ∗ R ∗ P ∗
         (R -∗ P -∗ receiver p x ∗ receiver q y ∗ runtime w None))%I.

  Theorem wp_tailmatch_api api worker e checks links :
    ut_program api worker e checks -∗ mem_compare (ut_compare e) -∗ ut_inputs e links -∗
    search_spec model runtime receiver MatchEnd api.
  Proof.
    iIntros "#Hcode #Hlib #Hinputs !>" (p q iv jv dv x y s t i j dir w Hi Hj Hd)
      "[Hp %Hx] [Hq %Hy] Hw".
    rewrite -numeric_equiv.
    iDestruct ("Hinputs" $! p q x y s t w with "[] [] Hp Hq Hw") as
      (R P) "(Hops & HR & HP & Hclose)"; [done|done|].
    iPoseProof (wp_tailmatch_storage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hj Hd
      with "Hcode Hlib Hops HR HP") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & HR & HP)".
    iDestruct ("Hclose" with "HR HP") as "(Hp & Hq & Hw)". iFrame "Hp Hq".
    iExists (Returned (search (Tail dir) s t i j)), w.
    iSplit; first by iPureIntro; left. by iFrame.
  Qed.
End API.
