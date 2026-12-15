From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Protocol.
From SnakeEyes.Iris Require Import Contract.

Section Protocol.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable capabilities : W -> O -> capability -> bool.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  (* Slot inspection executes no user code. Even a previously pending
     exception and the exact capability snapshot survive the check. *)
  Definition check_post check p o w err b : iProp Σ :=
    (⌜b = supports check (capabilities w o)⌝ ∗ receiver p o ∗ runtime w err)%I.

  Definition check_spec check (entry : binding Σ H bool) : iProp Σ :=
    (□ ∀ p o w err, receiver p o -∗ runtime w err -∗
       run entry p (check_post check p o w err))%I.

  (* Short-circuiting these two calls still computes exactly CheckIndex.
     The second check examines the same world as the first. *)
  Lemma run_index_number index number p o w err :
    check_spec CheckIndex index -∗ check_spec CheckNumber number -∗
    receiver p o -∗ runtime w err -∗
    run index p (λ b, if b then run number p (check_post CheckIndex p o w err)
                       else check_post CheckIndex p o w err false)%I.
  Proof.
    iIntros "#Hindex #Hnumber Hp Hw".
    iApply (run_wand with "(Hindex Hp Hw)"). iIntros (b) "(%Hb & Hp & Hw)".
    destruct b; last by rewrite /check_post; iFrame.
    iApply (run_wand with "(Hnumber Hp Hw)"). iIntros (b) "(%Hnumber & $ & $)".
    iPureIntro. symmetry in Hb. by rewrite Hnumber (index_is_numeric _ Hb).
  Qed.
End Protocol.
