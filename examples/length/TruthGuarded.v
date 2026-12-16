From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language Sequences MethodExamples TruthPriorityRun.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState ReservePool
  ReserveHeap TruthDispatch SequenceCheck ListCells ListServices.
From SnakeEyes.Examples.Length Require Import Code Proof Paired PairedMethod PairedBlock
  PairedServices TruthFields TruthCallback TruthMapping.

(* Reuse the physical size-dispatch proof after testing the mapping
   count. The two dispatchers share one receiver and one type table. *)
Section Guarded.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable thread interp cls mt : loc.
  Variable w : reserve_world.
  Variable p t base item : loc.
  Variable env : truth_symbols.
  Variable tables : table_kind -> loc.
  Variable mp sq : addr.
  Variable flags k : Z.
  Hypothesis ordinary : ordinary_pointer env p.
  Hypothesis list_flag : feature flags (1 ≪ 25) = true.
  Hypothesis count_range : 0 < k ≤ max_int u32.

  Local Notation success := (reserve_heap o c d thread interp cls mt w None).
  Local Notation failure := (recovered o c d thread interp cls mt w).
  Local Notation targets := (mapping_targets mp (Some sq)).
  Local Notation other := (other_truth_fields env t tables targets).
  Local Notation table := (tables SequenceTable).
  Local Notation setup := (method_setup token o c d thread interp cls mt w p t table base item sq flags k).
  Local Notation resources γ η :=
    (block_resources token γ η p t table base item sq flags k failure success (list_size_cell p 3)).
  Local Notation limit := (max_int ssize_t).

  Definition guarded_exit_post v :=
    (other ∗ ∃ γ η out after, ⌜guarded_run limit before_method out after ∧
      matching_method out after ∧ val_to_Z v ssize_t = Some (abi_length out)⌝ ∗
      resources γ η out after)%I.

  Theorem wp_reserved_guard client api size helpers :
    fntbl_entry client (impl_client_guarded_length api size) -∗
    mapping_entries env mp api helpers -∗ other -∗ setup size -∗
    WP call_ptr client p {{ guarded_exit_post }}.
  Proof.
    iIntros "Hclient Htest Hother Hsetup".
    iDestruct "Hsetup" as (imports symbols e append)
      "(Hroute & Hfn & Hapi & Hgrow & Hrollback & Hservices & Hpool & Hview & Harray)".
    iDestruct "Harray" as "(%Hitem & (Hflags & Hlo & Hhi & (Hn & Hcap & Hitems)) & Hslots)".
    iApply (wp_guard_from_count env p t tables mp (Some sq) ordinary
      with "Hclient Htest [Hview Hother] Hn"); first by split.
    { rewrite (split_sequence_target _ _ _ _ _ sq eq_refl). by iFrame. }
    iIntros "Hfields Hn".
    iEval (rewrite (split_sequence_target _ _ _ _ _ sq eq_refl)) in "Hfields".
    iDestruct "Hfields" as "[Hview Hother]".
    iDestruct (list_services_ready with "Hservices Hpool") as "[Hmem HK]".
    iMod bootstrap_method as (γ η) "(Hx & Hw & Hseq)".
    iPoseProof (wp_allocated_entry token γ η p t table base item sq flags k
      list_flag count_range failure success
      with "Hroute Hfn Hapi Hgrow Hrollback Hmem HK Hview
        [Hflags Hlo Hhi Hn Hcap Hitems Hslots] Hx Hw Hseq") as "H".
    { by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out after Hmatch) "H". iFrame "Hother".
    iExists γ, η, out, after. iFrame "H". iPureIntro. split; last done.
    apply guarded_outcomes; first done. destruct Hmatch as [[_ Hrun] _]. naive_solver.
  Qed.
End Guarded.
