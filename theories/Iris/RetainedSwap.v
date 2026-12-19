From stdpp Require Import gmultiset.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ArgumentSwap RetainedSwap.
From SnakeEyes.Iris Require Import Contract ArgumentSwap.
Require SnakeEyes.Iris.ArgumentProtocol.

(* When the saved value is independently protected, the explicit
   decrement is a non-finalizing count change. Both orders therefore
   sample the same published state. No disjointness of input, output
   and saved object is assumed. *)
Section Retained.
  Context {Σ : gFunctors} {W H V : Type} `{Countable Id}.
  Variable p q : H.
  Variable valid : V -> Prop.
  Variable receiver value : iProp Σ.
  Variable ref : Id -> V -> iProp Σ.
  Variable store : W -> gmultiset Id -> iProp Σ.
  Variable receipt : iProp Σ.

  Definition read get w rs x :=
    ArgumentProtocol.read get valid p receiver (store w rs) (store w (save rs x)) (ref x).
  Definition write put w t rs :=
    ArgumentProtocol.write put p q receiver value (store w rs) (store t rs).
  Definition release drop w rs x :=
    ArgumentProtocol.release drop (store w (save rs x)) (store w rs) (ref x) receipt.

  Theorem execute get put drop order w t rs x y :
    read get w rs x -∗ write put w t (save rs x) -∗
    read get t (earlier order rs x) y -∗
    release drop t (earlier order rs y) x -∗
    receiver -∗ value -∗ store w rs -∗
    calls get put drop valid order p q (λ v,receiver ∗ value ∗ ref y v ∗
      receipt ∗ store t (save rs y))%I.
  Proof.
    iIntros "Hsave Hset Hread Hdrop Hp Hq Hw".
    iApply (ArgumentProtocol.execute get put drop valid p q receiver value
      (ref x) (ref y) receipt order (store w rs) (store w (save rs x))
      (store t (save rs x)) (store t (middle order rs x y)) (store t (save rs y))
      with "Hsave Hset [Hread] [Hdrop] Hp Hq Hw").
    - by destruct order.
    - iEval (rewrite /release -before_drop -(after_drop _ _ x)) in "Hdrop".
      by destruct order.
  Qed.
End Retained.
