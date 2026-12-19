From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC Finalizers CollectorPass CyclicArguments RescuePass.
From SnakeEyes.CAPI Require Import Ssize GC.
From SnakeEyes.Examples.GC Require Import Code Proof.

Section Active.
  Context `{!refinedcG Σ} `{Countable Id} {E F : Type}.
  Variable runtime : gc_state (finalizer_world Id) -> option E -> iProp Σ.
  Variable driver : finalizer_ops Id F.

  (* The universal postcondition follows from uniqueness of completed
     passes. One execution trace alone would only exhibit this result. *)
  Theorem wp_active api w checked err :
    settled driver w checked ->
    collect_api runtime (traced_cycle driver) api -∗
    runtime (GCState true false w) err -∗
    WP Call (Val api) [] {{ v,
      ⌜index_value v (Z.of_nat (size (reclaimed checked)))⌝ ∗
      runtime (GCState true false (retire checked)) err }}.
  Proof.
    iIntros (Hunique) "#Hapi Hs".
    iApply (wp_wand with "(Hapi Hs)"). iIntros (v) "H".
    iDestruct "H" as (n Hv after Hcycle) "Hs".
    apply (exact_count _ _ _ _ _ Hunique) in Hcycle as [-> ->]. by iFrame.
  Qed.
End Active.

Section Rescue.
  Context `{!refinedcG Σ} {E : Type}.
  Variable runtime : gc_state (finalizer_world nat) -> option E -> iProp Σ.
  Local Notation state i := (runtime (GCState true false (world i))).

  Theorem wp_phase api i err :
    collect_api runtime (traced_cycle ops) api -∗ state i err -∗
    WP Call (Val api) [] {{ v, ⌜index_value v (Z.of_nat (count i))⌝ ∗ state (next i) err }}.
  Proof.
    iIntros "Hapi Hs".
    iPoseProof (wp_active runtime ops api _ _ err (unique i) with "Hapi Hs") as "H".
    by iEval (rewrite count_post sweep_post) in "H".
  Qed.

  Theorem wp_client_phase client api i err :
    fntbl_entry client (impl_client_collect api) -∗
    collect_api runtime (traced_cycle ops) api -∗ state i err -∗
    WP Call (Val client) [] {{ v, ⌜index_value v (Z.of_nat (count i))⌝ ∗ state (next i) err }}.
  Proof.
    iIntros "Hfn Hapi Hs". iApply (wp_phase with "[Hfn Hapi] Hs").
    by iApply (wp_collect with "Hfn Hapi").
  Qed.
End Rescue.
