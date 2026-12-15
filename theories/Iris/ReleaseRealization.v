From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Realization ReleaseAll.

Section Release.
  Context {Σ : gFunctors} {O : Type}.
  Lemma realize_drain (drop : binding Σ O unit) :
    realizable drop -> realizable (drain_binding drop).
  Proof.
    intros Hdrop items Φ. induction items as [|obj rest IH]; iIntros "H".
    - by iExists tt.
    - iMod (Hdrop obj _ with "H") as (u) "H". by iApply IH.
  Qed.
End Release.
