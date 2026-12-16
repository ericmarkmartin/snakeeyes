From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ParseArgs ArgumentSlots.
From SnakeEyes.Iris Require Import Contract ArgumentSlots Realization.

Section Positional.
  Context {Σ : gFunctors} {A O E P V : Type}.
  Variable get : binding Σ A (report O E).
  Variable put : binding Σ (P * V) unit.
  Variable signal : binding Σ (option E) unit.
  Variable encode : O -> V.

  (* The initial read chooses the writes and diagnostic. The destination
     walk retains every output word it skips. An error is installed only
     after any preceding writes are complete. *)
  Definition finish (r : report O E) (Φ : report O E -> iProp Σ) :=
    match status r with
    | Returned _ => Φ r
    | Raised e => run signal (Some e) (λ _, Φ r)
    end.

  Definition program : binding Σ (A * list P) (report O E).
  Proof.
    refine {| run := λ a Φ, run get a.1 (λ r, run (write encode put) (a.2,writes r)
      (λ _, finish r Φ)) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (r) "H".
    iApply (run_wand with "H"). iIntros (_) "H". rewrite /finish.
    destruct (status r) as [u|e]; first by iApply "Hk".
    iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_program :
    realizable get -> realizable put -> realizable signal -> realizable program.
  Proof.
    iIntros (Hget Hput Hsignal a Φ) "H". iMod (Hget a.1 _ with "H") as (r) "H".
    iMod (realize_write encode put Hput (a.2,writes r) _ with "H") as (_) "H".
    iExists r. iEval (rewrite /finish) in "H". destruct (status r) as [u|e]; first done.
    by iMod (Hsignal (Some e) _ with "H") as (_) "H".
  Qed.

  Variable cell : P -> V -> iProp Σ.
  Lemma run_program a ps vs Φ :
    can_store cell put -∗ cells cell ps vs -∗
    run get a (λ r, ⌜length (writes r) <= length ps⌝ ∗
      (cells cell ps (patch encode vs (writes r)) -∗ finish r Φ))%I -∗
    run program (a,ps) Φ.
  Proof.
    iIntros "#Hput Hs H". iApply (run_wand with "H"). iIntros (r) "[%Hlen H]".
    by iApply (run_write cell encode put ps vs (writes r) _ Hlen with "Hput Hs H").
  Qed.
End Positional.
