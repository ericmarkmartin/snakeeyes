From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import ObjectInit.
From SnakeEyes.CPython Require Import ReferenceCounts Thread GCHeader GCTrackFrame
  NoMemoryCode NoMemoryGuard NoMemoryApi ReserveState ReservePool ReserveHeap
  MemoryGC InitCode InitFrame InitVar InitApi InitGraph.

Section Recovery.
  Context `{!refinedcG Σ}.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Local Notation heap := (reserve_heap e c d t interp error_class mt).

  Definition recovery_entries api : iProp Σ :=
    (∃ helper xdec dec inc init,
      fntbl_entry api (impl_PyErr_NoMemory helper (get_thread c)) ∗
      reporter e helper xdec dec ∗ reserve_code e c d inc init)%I.

  Lemma wp_PyErr_NoMemory_reserve api w :
    recovery_entries api -∗ heap w None -∗
    WP Call (Val api) [] {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗
      heap (consume_reserve w) (Some (selected_error interp w)) }}.
  Proof.
    iIntros "Hcode Hw". iDestruct "Hcode" as (helper xdec dec inc init)
      "(Hapi & Hreport & #Hreserve)".
    iPoseProof "Hreserve" as "[(_ & _ & _ & #Hget) _]".
    iPoseProof (wp__PyThreadState_GET heap with "Hget []") as "#Hthread".
    { iApply reserve_thread_access. }
    iApply (wp_thread_forward with "Hapi Hthread Hw"). iIntros "Hw".
    by iApply (wp_report_reserve with "Hreport Hreserve Hw").
  Qed.

  Context `{!objectsG Σ loc}.
  Variable γ : object_names.
  Variable profile : loc -> option instance_layout.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Local Notation m := (instance_model profile interp).
  Local Notation runtime := (instance_runtime γ e c d t interp error_class mt).
  Local Notation receiver := (counted_receiver γ (λ p : loc, p)).
  Local Notation fresh := (instance_owner γ token).

  Lemma init_reserve a :
    recovery_entries (report_oom a) -∗ init_failure m runtime a.
  Proof.
    iIntros "#Hentries !>" (w) "[Htable Hw]".
    iPoseProof (wp_PyErr_NoMemory_reserve with "Hentries Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[-> Hw]".
    iSplit; first by iPureIntro; apply val_to_of_loc.
    iExists (selected_error interp (error_pool w)), (with_failure w).
    iSplit; first done. rewrite /instance_runtime /with_failure /=. by iFrame.
  Qed.

  Theorem wp_init_reserved a api :
    runtime_global (header_code a) = reserve_runtime d ->
    fntbl_entry api (init_body a None) -∗ init_entries a None -∗
    recovery_entries (report_oom a) -∗
    init_api m runtime receiver fresh (aligned_ticket token) api.
  Proof.
    iIntros (Hrt) "Hapi Hinit Hoom".
    iApply (wp_PyObject_Init with "Hapi Hinit [] [Hoom]").
    - by iApply init_graph.
    - by iApply (init_reserve with "Hoom").
  Qed.

  Theorem wp_init_var_reserved a api :
    runtime_global (header_code a) = reserve_runtime d ->
    fntbl_entry api (impl_PyObject_InitVar (report_oom a) (init_variable a)) -∗
    variable_entries a -∗ recovery_entries (report_oom a) -∗
    init_var_api m runtime receiver fresh (aligned_ticket token) api.
  Proof.
    iIntros (Hrt) "Hapi Hinit Hoom".
    iApply (wp_PyObject_InitVar with "Hapi Hinit [] [Hoom]").
    - by iApply init_graph.
    - by iApply (init_reserve with "Hoom").
  Qed.
End Recovery.
