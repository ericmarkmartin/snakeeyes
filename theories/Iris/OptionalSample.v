From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Tracing ParseArgs ArgumentSlots
  GraphArguments ArgumentExample RequiredObject RequiredSample FirstSlot.
From SnakeEyes.Iris Require Import Contract Ownership Collection CountedGraph CountedSweep
  CursorState ArgumentSlots GraphArguments RequiredHandle RequiredSample.

Definition optional_pair := Pattern 0 2 0.

Lemma optional_valid {Id : Type} (t : Id) bytes :
  matches optional_pair bytes -> valid TupleInput optional_pair bytes (Some t).
Proof.
  intros Hm. split; first done. split; first done.
  split; first by change (2 <= 8)%nat; lia. intros _. by exists t.
Qed.

Definition empty_heap := snapshot ArgumentExample.Empty.
Definition saved_owner := sweep empty_heap initial_roots.

Lemma empty_omits : omitted optional_pair empty_heap target.
Proof. split; done. Qed.

(* Initializing a fallback enables a different contract. The old
   claim that a first written argument exists is false here. *)
Lemma no_written_argument :
  ¬ ∃ out h, first_object (arguments system typ) optional_pair target empty_heap out h.
Proof. by apply no_first, empty_omits. Qed.

Section Example.
  Context `{!objectsG Σ nat, !ghost_varG Σ (option nat)}.
  Local Notation state := (λ γ ρ, counted γ ρ system typ).

  Definition owner_survives γ ρ :=
    (state γ ρ saved_owner initial_roots None ∗ group_facts γ (records saved_owner) ∗
     ⌜live saved_owner target⌝ ∗ retired γ value)%I.

  Lemma collect_owner γ ρ :
    state γ ρ empty_heap initial_roots None -∗ group_facts γ (records empty_heap) ==∗
    owner_survives γ ρ.
  Proof.
    iIntros "Hw Hfacts".
    iMod (counted_sweep γ ρ (reserve γ system typ empty_heap) empty_heap initial_roots None
      with "[$Hw $Hfacts]") as "([Hw Hfacts] & Hdead)".
    iModIntro. iFrame "Hw Hfacts".
    iSplit; first by iPureIntro; exact (kept ArgumentExample.Empty true).
    by iApply (retired_member _ _ _ _ (value_retired ArgumentExample.Empty true ltac:(done))
      with "Hdead").
  Qed.

  Context `{!ghost_varG Σ (cursor_cell nat)}.

  (* The first cell initially borrows the tuple itself. Promotion and
     release cancel exactly. A second unconsumed cell can still name
     a retired object without granting a right to use that object. *)
  Theorem execute_self_default :
    ⊢ |==> ∃ γ ρ d e,
      owner_survives γ ρ ∗ root γ target ∗ handle d (Some target) ∗ handle e (Some value).
  Proof.
    iMod (start_fixture (Original ArgumentExample.Empty)) as (γ ρ) "(Hw & Ht & Hfacts)".
    iMod (new_cell (inr (Some target))) as (d) "Hd".
    iMod (new_cell (inr (Some value))) as (e) "He".
    have Hvalid := optional_valid target (format optional_pair) (or_introl eq_refl).
    have Hsafe : prepared Some optional_pair empty_heap target (Some target) target.
    { intros _. split; first done.
      exists (receiver ArgumentExample.Empty). done. }
    iPoseProof (run_slot γ ρ system typ optional_pair empty_heap reserved target
      (format optional_pair) d [e] (Some target) [Some value] target Hvalid Hsafe eq_refl
      with "Ht [Hd He] Hw") as "H"; first by iFrame.
    iMod (realize_first γ ρ system typ (target,format optional_pair,d,[e]) _ with "H")
      as (y) "(%Hy & Hd & Hx & Hw)".
    have Hreport := proj1 (omission system typ _ _ _) empty_omits.
    have Hresult := from_default system typ _ _ _ target empty_omits.
    rewrite Hreport Hresult.
    iMod (collect_owner γ ρ with "Hw Hfacts") as "Hgraph".
    iModIntro. iExists γ,ρ,d,e. iDestruct "Hd" as "($ & $ & _)". by iFrame.
  Qed.
End Example.
