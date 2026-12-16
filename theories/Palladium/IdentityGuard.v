From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result SequenceStorage.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Execution Resources Typing Sequences Length Identity.

(* A guard compares the selected identity with a captured argument.
   Both outcomes preserve the complete environment. The failure branch
   additionally receives one local for the captured exception. *)
Section Guard.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable receivers : duo Id.
  Local Notation aux := (sequence_extra fault γ η).
  Implicit Types (Γ : environment Σ (sequence_state Id) Id).

  Lemma compare_identity Γ s y :
    operation_typed γ δ objects aux (guard_action fault receivers s) Γ y
      (try_post Γ (λ e, (e,unknown)::Γ)
        (y = pick receivers s) (λ e, e = fault ∧ y ≠ pick receivers s)).
  Proof.
    apply typed_by_update. iIntros (w) "Hy Hw Henv".
    iSplit.
    { iPureIntro. destruct (decide (y = pick receivers s)).
      - exists (Returned tt), w. split; last left; done.
      - exists (Raised fault), w. split; last right; done. }
    iIntros (out after [-> [[Heq ->]|[Hne ->]]]).
    - iModIntro. rewrite /try_post. by iFrame.
    - iMod (raise_fault with "Hw") as "Hw". iModIntro. iFrame "Hy Hw".
      rewrite /try_post /evidence big_sepL_cons /= left_id. by iFrame.
  Qed.
End Guard.
