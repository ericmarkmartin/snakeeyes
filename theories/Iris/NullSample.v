From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Tracing ParseArgs ArgumentSlots
  GraphArguments ArgumentExample RequiredObject RequiredSample DefaultOutput NullOutput.
From SnakeEyes.Iris Require Import Contract Ownership Collection CountedGraph CountedSweep
  GraphHandles CursorState ArgumentSlots GraphArguments RequiredHandle RequiredSample
  OptionalSample NullOutput.

(* Empty input with |OO versus O|O. In both cases the output words
   are unchanged and the client returns no object. *)
Definition empty_pattern (allow : bool) :=
  if allow then two_optional else pattern_for false.
Definition expected_indicator (allow : bool) :=
  if allow then None else Some typ.
Definition traced_roots allow := with_indicator reserved (expected_indicator allow).
Definition empty_after allow := sweep empty_heap (traced_roots allow).

Lemma empty_valid allow bytes :
  matches (empty_pattern allow) bytes ->
  valid TupleInput (empty_pattern allow) bytes (Some target).
Proof. destruct allow; [apply valid_optional|apply pattern_valid]. Qed.

Lemma empty_arity allow : arity (empty_pattern allow) = 2%nat.
Proof. by destruct allow. Qed.

Lemma empty_encoding allow :
  let r := null_result system typ (empty_pattern allow) empty_heap target in
  encode_result id None r = (None,expected_indicator allow) ∧
  pending r = expected_indicator allow ∧ with_return id reserved r = reserved.
Proof. by destruct allow. Qed.

Lemma empty_no_writes allow :
  writes (receipt system typ (empty_pattern allow) empty_heap target) = [].
Proof. by destruct allow. Qed.

Section Sweep.
  Context `{!objectsG Σ nat, !ghost_varG Σ (option nat)}.
  Local Notation state := (λ γ ρ, counted γ ρ system typ).

  Definition empty_collected γ ρ allow :=
    (state γ ρ (empty_after allow) reserved (expected_indicator allow) ∗
     group_facts γ (records (empty_after allow)) ∗ retired γ target ∗ retired γ value)%I.

  Lemma collect_empty γ ρ allow :
    state γ ρ empty_heap reserved (expected_indicator allow) -∗
    group_facts γ (records empty_heap) ==∗ empty_collected γ ρ allow.
  Proof.
    iIntros "Hw Hfacts".
    iMod (counted_sweep γ ρ (reserve γ system typ empty_heap) empty_heap reserved
      (expected_indicator allow) with "[$Hw $Hfacts]") as "([Hw Hfacts] & #Hdead)".
    iModIntro. iFrame "Hw Hfacts". iSplit.
    - iApply (retired_member _ _ _ (receiver ArgumentExample.Empty) with "Hdead").
      by destruct allow; vm_compute.
    - iApply (retired_member _ _ _ (record 0 Ordinary) with "Hdead").
      by destruct allow; vm_compute.
  Qed.

  Context `{!ghost_varG Σ (cursor_cell nat)}.

  Theorem execute_empty allow :
    ⊢ |==> ∃ γ ρ d e,
      empty_collected γ ρ allow ∗ handle d None ∗ handle e (Some value).
  Proof.
    iMod (start_fixture (Original ArgumentExample.Empty)) as (γ ρ) "(Hw & Ht & Hfacts)".
    iMod (new_cell (inr (None : option nat))) as (d) "Hd".
    iMod (new_cell (inr (Some value))) as (e) "He".
    set p := empty_pattern allow.
    iPoseProof (run_nullable γ ρ system typ p empty_heap reserved target (format p) d [e]
      None [Some value] (empty_valid _ _ (or_introl eq_refl)) (eq_sym (empty_arity allow))
      (λ _, eq_refl) with "Ht [Hd He] Hw") as "H"; first by iFrame.
    iMod (realize_first γ ρ system typ (target,format p,d,[e]) _ with "H") as (y) "H".
    destruct (empty_encoding allow) as (Hout & Herr & Hroots).
    iEval (unfold p; rewrite Hout empty_no_writes Herr Hroots) in "H".
    iDestruct "H" as "(%Hy & [Hd [He _]] & Hw)".
    iMod (collect_empty γ ρ allow with "Hw Hfacts") as "Hgraph".
    iModIntro. iExists γ,ρ,d,e. by iFrame.
  Qed.
End Sweep.
