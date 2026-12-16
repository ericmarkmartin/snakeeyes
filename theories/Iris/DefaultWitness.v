From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Tracing ParseArgs GraphArguments
  ArgumentExample RequiredSample DefaultOutput.
From SnakeEyes.Iris Require Import Contract Ownership Collection CountedGraph CountedSweep
  CursorState GraphArguments RequiredSample DefaultOutput.

Section Witness.
  Context `{!objectsG Σ nat, !ghost_varG Σ (option nat)}.
  Local Notation input := (snapshot Other).
  Local Notation after := (ArgumentExample.after Other true).
  Local Notation state := (λ γ ρ, counted γ ρ system typ).

  (* Neither the initial write of the input nor the untouched image
     of the other argument gives the caller a root. The diagnostic
     has its own reference in addition to the exception reserve. *)
  Definition rejected_default γ ρ :=
    (state γ ρ after reserved (Some system) ∗
     group_facts γ (records after) ∗ retired γ target ∗ retired γ value)%I.

  Lemma collect_rejection γ ρ :
    state γ ρ input reserved (Some system) -∗
    group_facts γ (records input) ==∗ rejected_default γ ρ.
  Proof.
    iIntros "Hw Hfacts".
    iMod (counted_sweep γ ρ (reserve γ system typ input) input reserved (Some system)
      with "[$Hw $Hfacts]") as "([Hw Hfacts] & #Hdead)".
    iModIntro. iFrame "Hw Hfacts". iSplit.
    - by iApply (retired_member _ _ _ _ (owner_retired Other true ltac:(done)) with "Hdead").
    - by iApply (retired_member _ _ _ _ (value_retired Other true ltac:(done)) with "Hdead").
  Qed.

  Context `{!ghost_varG Σ (cursor_cell nat)}.

  Theorem execute_rejection :
    ⊢ |==> ∃ γ ρ d e,
      rejected_default γ ρ ∗ handle d (Some target) ∗ handle e (Some value).
  Proof.
    iMod (start_fixture (Original Other)) as (γ ρ) "(Hw & Ht & Hfacts)".
    iMod (new_cell (inr (None : option nat))) as (d) "Hd".
    iMod (new_cell (inr (Some value))) as (e) "He".
    iPoseProof (run_optional γ ρ system typ input reserved target (format two_optional) d e
      None (Some value) (or_introl eq_refl) with "Ht Hd He Hw") as "H".
    iMod (realize_initialized γ ρ system typ (target,format two_optional,d,[e]) _ with "H")
      as (v) "(_ & Hd & He & _ & Hw)".
    iMod (collect_rejection γ ρ with "Hw Hfacts") as "Hbad".
    iModIntro. iExists γ,ρ,d,e. by iFrame.
  Qed.
End Witness.
