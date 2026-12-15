From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Operators.
From SnakeEyes.Iris Require Import Contract Operators.
From SnakeEyes.CAPI Require Import Binary Ternary Reference ObjectCall Operators.

Definition binary_arguments (api : loc) (pq : loc * loc) : expr :=
  call_pair api pq.1 pq.2.
Definition power_arguments (api : loc) (pqr : loc * loc * loc) : expr :=
  call_three api pqr.1.1 (val_of_loc pqr.1.2) pqr.2.

Section Operators.
  Context `{!refinedcG Σ}.
  Context {W O S E : Type}.
  Variable model : operator_model W O S E.
  Variable powers : power_model W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Theorem binary_spec_equiv request api :
    binary_spec model runtime receiver owned_ref request api ⊣⊢
    generic_binary_spec runtime receiver model request
      (object_binding owned_ref (binary_arguments api)).
  Proof.
    rewrite /generic_binary_spec -object_call_equiv.
    iSplit.
    - iIntros "#H !>" ([p q] [x y] w) "[Hp Hq] Hw".
      iApply (wp_wand with "(H Hp Hq Hw)"). iIntros (v) "($ & $ & $)".
    - iIntros "#H !>" (p q x y w) "Hp Hq Hw".
      iPoseProof ("H" $! (p,q) (x,y) w with "[$Hp $Hq] Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "([$ $] & $)".
  Qed.

  Theorem power_spec_equiv how api :
    power_spec powers runtime receiver owned_ref how api ⊣⊢
    generic_power_spec runtime receiver powers how
      (object_binding owned_ref (power_arguments api)).
  Proof.
    rewrite /generic_power_spec -object_call_equiv.
    iSplit.
    - iIntros "#H !>" ([[p q] r] [[x y] z] w) "(Hp & Hq & Hr) Hw".
      iApply (wp_wand with "(H Hp Hq Hr Hw)"). iIntros (v) "($ & $ & $ & $)".
    - iIntros "#H !>" (p q r x y z w) "Hp Hq Hr Hw".
      iPoseProof ("H" $! (p,q,r) (x,y,z) w with "[$Hp $Hq $Hr] Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "(($ & $ & $) & $)".
  Qed.
End Operators.
