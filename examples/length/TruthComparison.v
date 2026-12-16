From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Truth Memory Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership Size.
From SnakeEyes.Palladium Require Import Language Sequences Length Examples MethodExamples TruthPriorityBool.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState ReservePool
  SequenceCheck ListTake ListAppend ListRollback ListGrow ListServices TruthDispatch.
From SnakeEyes.Examples.Length Require Import Code Proof TruthFields TruthCallback TruthAllocated.

(* With nb_bool installed the generated caller never invokes its
   second API, even if both length methods are present and nonzero.
   Both exits preserve the state reached by the truth callback. *)
Section Boolean.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable thread interp cls mt : loc.
  Variable pool : reserve_world.
  Variable p t base item : loc.
  Variable flags k cap : Z.
  Variable syms : truth_symbols.
  Variable tables : table_kind -> loc.
  Variable nb : addr.
  Variable mp : option addr.
  Variable sq : addr.
  Local Notation view := (truth_fields syms p t tables (test_targets nb mp sq)).
  Local Notation array := (truth_array token o c d thread interp cls mt pool p t base item flags k cap).
  Local Notation core γ η := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation row γ η items w :=
    (sequence_type γ η receiver_header ListPayload items (Some (Override 7)) w 3%nat).
  Local Notation trace := (boolean_guard_run (max_int ssize_t)).

  Definition boolean_guard_post v :=
    (view ∗ ∃ γ η, root γ 3%nat ∗
      ((⌜trace 2 (Returned 0) after_method ∧ val_to_Z v ssize_t = Some 0⌝ ∗
        core γ η after_method None ∗ row γ η [4%nat;4%nat;3%nat] after_method ∗ array None) ∨
       (⌜trace 1 (Raised 5%nat) before_method ∧ val_to_Z v ssize_t = Some (-1)⌝ ∗
        core γ η before_method (Some 5%nat) ∗ row γ η receiver_items before_method ∗
        array (Some 5%nat))))%I.

  Theorem wp_boolean_guard client api size append env e :
    ordinary_pointer syms p -> feature flags (1 ≪ 25) = true -> 0 < k ≤ max_int u32 ->
    fntbl_entry client (impl_client_guarded_length api size) -∗
    direct_entries syms nb api append -∗ view -∗
    append_entries env append -∗ grow_entries env e -∗ rollback_entries e k -∗
    list_services token o c d e -∗ truth_initial token o c d thread interp cls mt pool p t base item flags k cap -∗
    WP call_ptr client p {{ boolean_guard_post }}.
  Proof.
    iIntros (Hordinary Hflag Hk) "Hclient Hapi Hview Happ Hgrow Hrollback Hservices Hcells".
    iApply (wp_client_guarded_length with "Hclient").
    iPoseProof (relay_direct (E := nat) p api) as "Hdirect".
    iPoseProof (wp_reserved_truth_via token o c d thread interp cls mt pool p t base item
      flags k cap syms tables nb mp sq IsTrue api api append env e Hordinary Hflag Hk
      with "Hdirect Hapi Hview Happ Hgrow Hrollback Hservices Hcells") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hview H]".
    iDestruct "H" as (γ η) "[Hx [[%Hv H]|[%Hv H]]]".
    - iExists 0. iSplit; first by iPureIntro; exact (proj2 Hv). iLeft. iSplit; first by iLeft.
      iIntros (u Hu). iFrame "Hview". iExists γ, η. iFrame "Hx". iLeft. iFrame "H".
      iPureIntro. split; last done. apply boolean_guard_exact. by left.
    - iExists (-1). iSplit; first by iPureIntro; exact (proj2 Hv). iLeft. iSplit; first by iRight.
      iIntros (u Hu). iFrame "Hview". iExists γ, η. iFrame "Hx". iRight. iFrame "H".
      iPureIntro. split; last done. apply boolean_guard_exact. by right.
  Qed.
End Boolean.
