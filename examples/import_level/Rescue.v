From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Objects Tracing LastRoot Weakrefs WeakStorage WeakHandoff
  CacheScene ImportScene ByteImportScene ByteLifetime ImportRescue RescueGraph RescueEviction.
From SnakeEyes.Iris Require Import Ownership CountedTransition ByteLifetime ImportRescue RescueEviction.
From SnakeEyes.CAPI Require Import Unary Reference AsciiConversion ThenClear.
From SnakeEyes.Examples.ImportLevel Require Import Code Proof ByteClients Observe.

Section Repeat.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (weak_link nat),
    !ghost_varG Σ (ImportScene.state * option nat)}.
  Variable runtime : ImportScene.state -> option nat -> iProp Σ.
  Variable owned : loc -> nat -> iProp Σ.
  Variable exception_type : ImportScene.state -> nat -> loc.
  Variable top api gate occurred drop client : loc.
  Local Notation calls := (discards source runtime owned exception_type top api gate occurred drop).
  Local Notation loan := AsciiConversion.name.
  Local Notation strong := (read_weak (stored_weak watch) AcquireTarget observer
    linked (Returned (Some transient)) linked).

  (* The loader's object would be eligible for retirement on this
     drop. Its finalizer reinstalls it, introducing a real path to the
     result from the rooted table, independent of any weak observer. *)
  Lemma wp_save arg :
    calls -∗ loan arg encoded -∗ runtime begin None -∗
    WP call_ptr gate arg.1 {{ v,loan arg encoded ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime resurrected None ∗ ∃ γ η κ, cached γ η κ resurrected ∗
      ⌜strong ∧ reaches (weak_heap linked) stable transient ∧
        last_root (weak_heap watched) (stable ⊎ {[+ CacheScene.name +]}) transient = true ∧
        last_root (weak_heap linked) stable transient = false⌝ }}.
  Proof.
    iIntros "Hcalls Harg Hw".
    set receipt := (λ t,∃ γ η κ, cached γ η κ t ∗
      ⌜strong ∧ reaches (weak_heap linked) stable transient ∧
        last_root (weak_heap watched) (stable ⊎ {[+ CacheScene.name +]}) transient = true ∧
        last_root (weak_heap linked) stable transient = false⌝)%I.
    iApply (wp_at_release source runtime owned exception_type top api gate occurred drop
      arg encoded begin transient before receipt valid first_allowed first
      with "Hcalls Harg Hw").
    iMod start as (γ η κ) "H". iModIntro. iIntros (after Ha).
    change (after = resurrected) in Ha. subst after.
    iMod (resurrect with "H") as "[H %Hprobe]". iModIntro. iExists γ,η,κ.
    iFrame "H". iPureIntro. exact (conj Hprobe (conj reachable (conj before_install retained))).
  Qed.

  (* A fresh decoding with an equal spelling finds the stored object.
     The new independent result survives the second import's cleanup. *)
  Theorem wp_reimport arg :
    fntbl_entry client (impl_client_repeat_import gate top) -∗
    calls -∗ loan arg encoded -∗ runtime begin None -∗
    WP call_ptr client arg.1 {{ v,loan arg encoded ∗
      new_ref_result runtime owned (Returned transient) repeated v ∗
      ⌜imports repeated = imports resurrected ∧ ImportScene.slot repeated = Brief⌝ ∗
      ∃ γ η κ, returned_again γ η κ }}.
  Proof.
    iIntros "Hfn (#Hcalls & Hgate & Hd & Ho) Harg Hw".
    iApply (wp_repeat_steps with "Hfn").
    iPoseProof (wp_save arg with "[$Hcalls $Hgate $Hd $Ho] Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Harg & %Hv & Hw & H)".
    iDestruct "H" as (γ η κ) "[H _]".
    iRight. iSplitR.
    { iExists NULL_loc. iSplit; first done. iApply wp_if_precond_null. }
    iMod (repeat_lookup with "H") as "Hgraph".
    iPoseProof (wp_reply source runtime owned top api arg encoded resurrected
      (Returned transient) repeated valid second_allowed second with "Hcalls Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (r) "[$ $]".
    iSplit; first by iPureIntro; destruct no_reload as [Hhooks [Hslot _]].
    iExists γ,η,κ. iExact "Hgraph".
  Qed.

  (* The caller may consume the returned handle in an actual decref.
     The runtime must then be in the state with the live cache entry.
     The separate graph continuation models subsequent eviction. *)
  Corollary wp_reimport_eviction arg :
    fntbl_entry client (impl_client_repeat_import gate top) -∗
    calls -∗ loan arg encoded -∗ runtime begin None -∗
    WP call_ptr client arg.1 {{ v,loan arg encoded ∗
      new_ref_result runtime owned (Returned transient) repeated v ∗
      (new_ref_result runtime owned (Returned transient) repeated v -∗
        WP Call (Val drop) [Val v] {{ _,runtime relinquished None ∗
          ⌜ImportScene.slot relinquished = Brief⌝ ∗
          (|==> ∃ γ η, root γ primary ∗ object_fact γ primary 1 data ∗
            retired γ transient ∗ retired γ observer ∗
            counted γ (weak_heap (expire cleared observer)) η value_released table None ∗
            ⌜strong ∧ final_receipt⌝) }}) }}.
  Proof.
    iIntros "Hfn (Hcalls & Hgate & #Hd & Ho) Harg Hw".
    iPoseProof (wp_reimport arg with "Hfn [$Hcalls $Hgate $Hd $Ho] Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & _ & H)".
    iDestruct "H" as (γ η κ) "H".
    iIntros "[Hr Hw]".
    iApply (wp_wand with "(Hd Hr Hw)"). iIntros (ignored) "Hdrop".
    iDestruct "Hdrop" as (after Hafter) "Hw".
    change (after = relinquished) in Hafter. subst after.
    iFrame "Hw". iSplit; first by iPureIntro; exact (proj1 absent).
    iMod (retire_rescued with "H") as "H". iModIntro.
    iExists γ,η. iExact "H".
  Qed.
End Repeat.
