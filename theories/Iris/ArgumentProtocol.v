From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ArgumentSwap.
From SnakeEyes.Iris Require Import Contract Realization ArgumentSwap.

(* Linear services for an individual swap, with a distinct state at
   each call boundary. A getter result and the two input loans can be
   framed independently across the explicit release. *)
Section Protocol.
  Context {Σ : gFunctors} {H V : Type}.
  Variable get : binding Σ H V.
  Variable put : binding Σ (H * H) unit.
  Variable drop : binding Σ V unit.
  Variable valid : V -> Prop.
  Variable p q : H.
  Variable receiver value : iProp Σ.
  Implicit Types (A B : iProp Σ) (ref : V -> iProp Σ).

  Definition read A B ref :=
    (receiver -∗ A -∗ run get p (λ v, ⌜valid v⌝ ∗ receiver ∗ ref v ∗ B))%I.

  Definition write A B :=
    (receiver -∗ value -∗ A -∗ run put (p,q) (λ _,receiver ∗ value ∗ B))%I.

  Definition release A B ref (receipt : iProp Σ) :=
    (∀ v,ref v -∗ A -∗ run drop v (λ _,receipt ∗ B))%I.

  Variable saved answer : V -> iProp Σ.
  Variable receipt : iProp Σ.

  Theorem execute order start held installed middle final :
    read start held saved -∗ write held installed -∗
    read (sample order installed middle) (sample order middle final) answer -∗
    release (sample order middle installed) (sample order final middle) saved receipt -∗
    receiver -∗ value -∗ start -∗
    calls get put drop valid order p q (λ v,
      receiver ∗ value ∗ answer v ∗ receipt ∗ final)%I.
  Proof.
    iIntros "Hsave Hset Hread Hdrop Hp Hq Hstart".
    iApply (run_wand get with "(Hsave Hp Hstart)").
    iIntros (s) "($ & Hp & Hs & Hheld)".
    iApply (run_wand put with "(Hset Hp Hq Hheld)").
    iIntros (_) "(Hp & Hq & Hw)". destruct order.
    - iApply (run_wand get with "(Hread Hp Hw)").
      iIntros (v) "($ & Hp & Hv & Hw)".
      iApply (run_wand drop with "(Hdrop Hs Hw)"). iIntros (_) "[$ $]". by iFrame.
    - iApply (run_wand drop with "(Hdrop Hs Hw)"). iIntros (_) "[Hreceipt Hw]".
      iApply (run_wand get with "(Hread Hp Hw)"). iIntros (v) "($ & $ & $ & $)". by iFrame.
  Qed.

  Lemma realize order Φ :
    realizable get -> realizable put -> realizable drop ->
    calls get put drop valid order p q Φ ==∗ ∃ v, Φ v.
  Proof.
    iIntros (Hget Hput Hdrop) "H".
    iMod (Hget p _ with "H") as (s) "[_ H]".
    iMod (Hput _ _ with "H") as (_) "H". destruct order.
    - iMod (Hget _ _ with "H") as (v) "[_ H]".
      iMod (Hdrop _ _ with "H") as (_) "H". by iExists v.
    - iMod (Hdrop _ _ with "H") as (_) "H".
      iMod (Hget _ _ with "H") as (v) "[_ H]". by iExists v.
  Qed.
End Protocol.
