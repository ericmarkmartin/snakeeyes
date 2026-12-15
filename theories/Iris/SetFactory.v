From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictStorage SetStorage SetFactory.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization RealizeOwned ObjectCall SetStorage SetState Collections.
From SnakeEyes.Iris Require Import StorageRead.

Section Factory.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Variable classes : set_classes Id.
  Variable target : Id.
  Local Notation state := (set_world Id).
  Local Notation store := (set_store γ η κ ζ).
  Local Notation fact := (set_fact γ ζ target 1).
  Local Notation hold := (root γ).
  Local Notation own := (graph_handle γ).
  Local Notation free w := (SetFactory.fresh target w).
  Local Notation given w := (prepared classes target w).
  Local Notation created w frozen := (allocate classes target w frozen).
  Implicit Types (w : state) (frozen : bool) (err : option Id).

  (* The low-level primitive consumes the reservation and publishes
     one new root and a mutable storage fact for the runtime. The class
     guard determines which operations callers may use on that fact. *)
  Definition provision frozen : binding Σ unit (option Id).
  Proof.
    refine {| run := λ _ Φ, (∃ w rs, ⌜given w⌝ ∗ store w rs ∗
      (store (created w frozen) (rs ⊎ {[+ target +]}) -∗
       fact (header classes frozen) fresh_set -∗ hold target -∗ Φ (Some target)))%I |}.
    iIntros (u Φ Ψ) "H Hk". iDestruct "H" as (w rs Hready) "[Hs H]".
    iExists w,rs. iFrame. iSplit; first done. iIntros "Hs Hf Hx".
    iApply "Hk". by iApply ("H" with "Hs Hf Hx").
  Defined.

  Lemma realize_provision frozen : realizable (provision frozen).
  Proof.
    iIntros (u Φ) "H". iDestruct "H" as (w rs [Hfree Hclasses]) "[Hs Hk]".
    iMod (allocate_set γ η κ ζ w rs target (class_for classes frozen)
      Hfree (Hclasses frozen) with "Hs") as "(Hs & Hf & Hx & _)".
    iModIntro. iExists (Some target). by iApply ("Hk" with "Hs Hf Hx").
  Qed.

  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable memory_error : Id.
  Local Notation installed := (set_runtime γ η κ ζ δ target memory_error).

  Definition reservation w err : iProp Σ :=
    (⌜given w⌝ ∗ ∃ rs, store w rs ∗ hold memory_error ∗ error_slot γ δ err)%I.
  Definition factory_runtime w err : iProp Σ := (reservation w err ∨ installed w err)%I.

  Lemma installed_used w err : installed w err -∗ ⌜~ free w⌝.
  Proof.
    rewrite state_storage.
    iDestruct 1 as (rs h p) "[Hs [Hf _]]".
    iDestruct (set_lookup with "Hs Hf") as %Hrow.
    iDestruct "Hs" as "(_ & _ & %Hconsistent)".
    iPureIntro. have Hobj := proj2 (proj2 (Hconsistent _ _ _ Hrow)).
    rewrite /object_at in Hobj. rewrite /SetFactory.fresh /SetFactory.heap Hobj. discriminate.
  Qed.

  Lemma allocated_runtime w err :
    ~free w -> factory_runtime w err ⊣⊢ installed w err.
  Proof.
    iIntros (Hused). iSplit; last by iIntros "H"; iRight.
    iIntros "[H|$]". iDestruct "H" as "[%Hgiven _]". by destruct (Hused (proj1 Hgiven)).
  Qed.

  Definition available := read_set γ η κ ζ (λ w (_ : unit), bool_decide (free w)).
  Definition make frozen : binding Σ (option Id) (option Id).
  Proof.
    refine {| run := λ argument Φ, (⌜argument = None⌝ ∗ run available tt (λ space,
      if space then run (provision frozen) tt Φ
      else run (graph_raise γ δ) (Some memory_error) (λ _, Φ None)))%I |}.
    iIntros (arg Φ Ψ) "[Harg H] Hk". iFrame "Harg".
    iApply (run_wand available with "H"). iIntros ([]) "H".
    - by iApply (run_wand (provision frozen) with "H Hk").
    - iApply (run_wand (graph_raise γ δ) with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_make frozen : realizable (make frozen).
  Proof.
    iIntros (arg Φ) "[_ H]".
    iMod (realize_read_set γ η κ ζ (λ w (_ : unit), bool_decide (free w))
      tt _ with "H") as ([]) "H".
    - by iApply (realize_provision frozen tt).
    - iMod (realize_raise γ δ (Some memory_error) _ with "H") as (_) "H". by iExists None.
  Qed.

  Definition null_input (p x : option Id) : iProp Σ := ⌜p = None /\ x = None⌝.
  Definition constructor frozen :=
    owned_binding (@eq (option Id)) own (make frozen) (E := Id).

  Variable base : collection_model state Id Id.
  Local Notation model := (factory classes target memory_error base).

  Lemma constructor_correct frozen :
    ⊢ set_new_spec model factory_runtime null_input frozen (constructor frozen).
  Proof.
    iIntros "!>" (p x w [-> ->]) "[Hready|Hw]".
    - iDestruct "Hready" as "[%Hready H]".
      iDestruct "H" as (rs) "(Hs & He & Herr)". iSplit; first done.
      iApply (run_storage_read store (λ w (_ : unit), Some (bool_decide (free w)))
        w rs tt (bool_decide (free w)) _ eq_refl with "Hs").
      iIntros "Hs". rewrite (bool_decide_true _ (proj1 Hready)).
      iExists w,rs. iFrame "Hs". iSplit; first done.
      iIntros "Hs Hf Hx". iExists (Returned target).
      iSplitL "Hx"; first by iExists target; iFrame.
      iExists (created w frozen). iSplit.
      { iPureIntro. by apply (create_at classes target memory_error base w frozen Hready). }
      iSplit; first done. iRight. rewrite state_storage.
      iExists _,_,_. by iFrame.
    - iDestruct (installed_used with "Hw") as %Hused. iSplit; first done.
      iApply (read_current γ η κ ζ δ target memory_error _ _ _ _ _ with "Hw").
      iIntros "Hw". rewrite (bool_decide_false _ Hused).
      iDestruct (reserve_live with "Hw") as %Hlive.
      iPoseProof (graph_raise_spec γ δ SetState.heap (extra γ η κ ζ target memory_error)
        w None memory_error Hlive with "Hw") as "H".
      iApply (run_wand (graph_raise γ δ) with "H"). iIntros (_) "Hw".
      iExists (Raised memory_error). iSplit; first done.
      iExists w. iSplit.
      { iPureIntro. by apply (exhausted_at classes target memory_error base w frozen Hused). }
      iSplit; first done. by iRight.
  Qed.
End Factory.
