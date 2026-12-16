From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract Publication Realization StorageRead.

(* Consult the current store and transfer control to exactly one
   handler, including the handler for a missing slot. The selected
   callback receives the original loan and the entire current world. *)
Section Dispatch.
  Context {Σ : gFunctors} {W O Slot A E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable lookup : W -> O -> option Slot.
  Local Notation entry := (binding Σ O (api_result A E)).
  Variable handlers : Slot -> entry.
  Variable fallback : entry.
  Local Notation route := (selected_handler lookup handlers fallback).

  Definition pick (s : option Slot) :=
    match s with Some method => handlers method | None => fallback end.

  Definition reader := storage_read runtime (λ w x, Some (lookup w x)).

  Definition dispatch : entry.
  Proof.
    refine {| run := λ x Φ, run reader x (λ s, run (pick s) x Φ) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand reader with "H").
    iIntros (s) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma run_dispatch w x Φ :
    runtime w None -∗ (runtime w None -∗ run (route w x) x Φ) -∗ run dispatch x Φ.
  Proof.
    iIntros "Hw Hk". iExists w,None,(lookup w x). iFrame "Hw". by iSplit.
  Qed.

  Lemma forwards (hold : O -> iProp Σ) :
    ⊢ forwards_to_handler runtime (logical_handle hold) lookup handlers fallback dispatch.
  Proof.
    iIntros "!>" (p x w Φ) "[-> Hx] Hw Hk".
    iApply (run_dispatch w with "Hw"). iIntros "Hw". iApply ("Hk" with "[Hx] Hw"). by iFrame.
  Qed.

  (* A partial-correctness specification of a callback does not
     guarantee that it returns. Require separate termination evidence
     when producing a result and updated resources. *)
  Lemma realize_dispatch :
    (forall s, realizable (handlers s)) -> realizable fallback -> realizable dispatch.
  Proof.
    iIntros (Hhandlers Hfallback x Φ) "H".
    iMod (realize_storage_read _ _ x _ with "H") as ([s|]) "H".
    - by iApply (Hhandlers s x).
    - by iApply (Hfallback x).
  Qed.
End Dispatch.
