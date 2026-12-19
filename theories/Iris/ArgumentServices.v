From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ArgumentSwap ContextCases ArgsFinalizer ArgumentOrder.
From SnakeEyes.Iris Require Import Contract ArgumentSwap.
Require SnakeEyes.Iris.ArgumentProtocol.

(* Specialize the linear call protocol to the checked callback path.
   The same obligations can be met by graph updates or physical WPs. *)
Section Services.
  Context {Σ : gFunctors} {H V : Type}.
  Variable p q : H.
  Variable valid : V -> Prop.
  Variable receiver value : iProp Σ.
  Variable own : nat -> V -> iProp Σ.
  Variable state : boundary -> iProp Σ.
  Variable receipt : iProp Σ.

  Definition read get b :=
    ArgumentProtocol.read get valid p receiver (state b) (state (copy b)) (own (item b)).
  Definition write put twice :=
    ArgumentProtocol.write put p q receiver value (state (held twice)) (state (written twice)).
  Definition release drop twice order :=
    ArgumentProtocol.release drop (state (awaiting twice order)) (state (unwound order))
      (own old) receipt.

  Theorem execute get put drop twice order :
    read get (initial twice) -∗ write put twice -∗
    read get (reading twice order) -∗ release drop twice order -∗
    receiver -∗ value -∗ state (initial twice) -∗
    calls get put drop valid order p q (λ v,
      receiver ∗ value ∗ own (answer order) v ∗ receipt ∗ state (issued order))%I.
  Proof.
    iIntros "Hsave Hset Hread Hdrop Hp Hq Hw".
    iApply (ArgumentProtocol.execute get put drop valid p q receiver value
      (own old) (own (answer order)) receipt order
      (state (initial twice)) (state (held twice)) (state (written twice))
      (state (middle twice order)) (state (issued order))
      with "Hsave Hset [Hread] [Hdrop] Hp Hq Hw").
    - iEval (rewrite /read current_answer read_exit) in "Hread".
      by destruct order.
    - iEval (rewrite /release -drop_entry -(drop_exit twice)) in "Hdrop".
      by destruct order.
  Qed.
End Services.
