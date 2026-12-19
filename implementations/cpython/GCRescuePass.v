From iris.base_logic.lib Require Import ghost_map ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC Finalizers ContextActions CyclicArguments RescuePass.
From SnakeEyes.Iris Require Import Ownership CollectorPass RescuePass.
From SnakeEyes.CAPI Require Import Ssize GC.
From SnakeEyes.Examples.GC Require Import Code CollectExact.
From SnakeEyes.CPython Require Import Raised GCControlCode GCControlState GCControl
  GCCollectFrame GCCollect.

Section Linked.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat),
    !ghost_mapG Σ nat bool}.
  Variable γ : object_names.
  Variable η κ : gname.
  Variable ptr : nat -> loc.
  Variable extra : bool -> phase -> iProp Σ.
  Variable e : control_env.
  Variable d : collect_env.
  Variable t interp : loc.

  Definition owned p x := (⌜p = ptr x⌝ ∗ root γ x)%I.
  Definition assets busy i := (stage γ η κ i ∗ extra busy i)%I.
  Definition rest busy := CollectorPass.active world (assets busy).
  Definition runtime := gc_runtime e t interp (cycle_heap t rest owned).
  Definition state i err :=
    (gc_context e t interp ∗ switch_cell interp true ∗
      assets false i ∗ pending_ref owned t err)%I.

  Lemma exact_state i err :
    runtime (GCState true false (world i)) err ⊣⊢ state i err.
  Proof.
    rewrite /runtime /gc_runtime /cycle_heap /state /rest /=.
    by rewrite (expose world (assets false) i injective).
  Qed.

  (* The driver sees an empty indicator. Its contract includes all
     scheduling, method calls and restoration of the active guard.
     PyGC_Collect's guard and indicator save/restore execute here. *)
  Theorem wp_phase_client client api xdec dec i err :
    fntbl_entry client (impl_client_collect api) -∗
    fntbl_entry api (collect_body e d) -∗
    fntbl_entry (current_thread e) (impl__PyThreadState_GET (gc_tls e)) -∗
    saved_indicator_entries d xdec dec -∗
    driver e d t interp rest owned (traced_cycle ops) -∗ state i err -∗
    WP Call (Val client) [] {{ v,
      ⌜index_value v (Z.of_nat (count i))⌝ ∗ state (next i) err }}.
  Proof.
    iIntros "Hclient Hfn Hthread Hentries Hdriver Hs".
    iPoseProof (wp_collect_client e d t interp rest owned (traced_cycle ops)
      client api xdec dec with "Hclient Hfn Hthread Hentries Hdriver") as "#Hapi".
    iEval (rewrite -exact_state) in "Hs".
    iPoseProof (wp_phase runtime client i err with "Hapi Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hs]". by rewrite -exact_state.
  Qed.
End Linked.
