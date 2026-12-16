From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Modules ImportCache CacheStatus CacheConfirmation.
From SnakeEyes.Iris Require Import Contract Methods LengthConversion OperatorPhase Realization.

Section Finish.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation release := (release_value (module_ops m)).
  Local Notation result := (api_result (option O) E).
  Local Notation refs := (success_refs (accepted_ref hold)).

  Variable drop : binding Σ O unit.
  Variable prune : binding Σ E unit.
  Definition trim_spec := (□ ∀ e w, runtime w (Some e) -∗
    run prune e (λ _, ∃ after, ⌜trim m e w after⌝ ∗ runtime after (Some e)))%I.

  (* A second hit supplies an additional occurrence, even on identity.
     That occurrence is always dropped. Only the identity path returns
     the first one, with its root intact. *)
  Definition finish_read (old : O) : binding Σ result result.
  Proof.
    refine {| run := λ seen Φ,
      match seen with
      | Returned (Some fresh) => run drop fresh (λ _,
          if same m fresh old then Φ (Returned (Some old))
          else run drop old (λ _, Φ (Returned None)))
      | Returned None => run drop old (λ _, Φ (Returned None))
      | Raised e => run drop old (λ _, run prune e (λ _, Φ (Raised e)))
      end |}.
    iIntros ([[fresh|]|e] Φ Ψ) "H Hk"; iApply (run_wand drop with "H"); iIntros (_) "H".
    - destruct (same m fresh old); first by iApply "Hk".
      iApply (run_wand drop with "H"). iIntros (_) "H". by iApply "Hk".
    - by iApply "Hk".
    - iApply (run_wand prune with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_finish old :
    realizable drop -> realizable prune -> realizable (finish_read old).
  Proof.
    iIntros (Hd Ht [[fresh|]|e] Φ) "H".
    - iMod (Hd fresh _ with "H") as (_) "H".
      destruct (same m fresh old); first by iExists (Returned (Some old)).
      iMod (Hd old _ with "H") as (_) "H". by iExists (Returned None).
    - iMod (Hd old _ with "H") as (_) "H". by iExists (Returned None).
    - iMod (Hd old _ with "H") as (_) "H".
      iMod (Ht e _ with "H") as (_) "H". by iExists (Raised e).
  Qed.

  Theorem run_finish old seen w :
    drop_value_spec runtime hold release drop -∗ trim_spec -∗
    hold old -∗ refs seen -∗ runtime w (pending seen) -∗
    run (finish_read old) seen (λ out, ∃ after,
      ⌜finish m old seen w out after⌝ ∗ refs out ∗ runtime after (pending out)).
  Proof.
    iIntros "#Hdrop #Htrim Hold Hseen Hw".
    destruct seen as [[fresh|]|e].
    - iApply (run_wand drop with "(Hdrop Hseen Hw)"). iIntros (_) "H".
      iDestruct "H" as (mid Hfresh) "Hw".
      rewrite /finish /retirement. destruct (same m fresh old) as [->|Hne].
      + iExists mid. by iFrame.
      + iApply (run_wand drop with "(Hdrop Hold Hw)"). iIntros (_) "H".
        iDestruct "H" as (after Hold) "Hw". iExists after. iFrame.
        iPureIntro. split; first done. by exists mid.
    - iApply (run_wand drop with "(Hdrop Hold Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hold) "Hw". iExists after. by iFrame.
    - iApply (run_wand drop with "(Hdrop Hold Hw)"). iIntros (_) "H".
      iDestruct "H" as (mid Hold) "Hw".
      iApply (run_wand prune with "(Htrim Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Htrim) "Hw". iExists after. iFrame.
      iPureIntro. split; first done. by exists mid.
  Qed.
End Finish.
