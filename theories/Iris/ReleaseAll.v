From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError.
From SnakeEyes.Iris Require Import Contract LengthConversion.

Section Drain.
  Context {Σ : gFunctors} {Id : Type}.
  Variable drop : binding Σ Id unit.
  Implicit Types (items : list Id).

  Fixpoint run_drops items (Φ : unit -> iProp Σ) :=
    match items with
    | [] => Φ tt
    | y :: rest => run drop y (λ _, run_drops rest Φ)
    end.

  Definition drain_binding : binding Σ (list Id) unit.
  Proof.
    refine {| run := run_drops |}. intros items Φ Ψ.
    induction items as [|y rest IH]; iIntros "H Hk".
    - by iApply "Hk".
    - iApply (run_wand drop with "H"). iIntros (u) "H". by iApply (IH with "H Hk").
  Defined.

End Drain.

Section Release.
  Context {Σ : gFunctors} {W Id E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable release : Id -> option E -> W -> W -> Prop.

  (* The same exception stays pending as each successive finalizer
     sees the preceding finalizer's effects. Each list occurrence
     consumes one distinct ownership resource, even for equal IDs. *)
  Lemma run_release_all drop items err w :
    drop_value_spec runtime hold release drop -∗
    ([∗ list] x ∈ items, hold x) -∗ runtime w err -∗
    run (drain_binding drop) items (λ _,
      ∃ after, ⌜release_all release items err w after⌝ ∗ runtime after err)%I.
  Proof.
    revert w. induction items as [|x rest IH]; iIntros (w) "#Hdrop Hrefs Hw".
    - iExists w. by iFrame.
    - iDestruct "Hrefs" as "[Hx Hrefs]".
      iApply (run_wand drop with "(Hdrop Hx Hw)"). iIntros (u) "H".
      iDestruct "H" as (mid Hrelease) "Hw".
      iPoseProof (IH mid with "Hdrop Hrefs Hw") as "H".
      iApply (run_wand (drain_binding drop) with "H"). iIntros (u') "H".
      iDestruct "H" as (after Htail) "Hw". iExists after. iFrame.
      iPureIntro. by exists mid.
  Qed.
End Release.
