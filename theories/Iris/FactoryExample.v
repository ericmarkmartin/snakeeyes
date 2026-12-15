From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictStorage SetStorage LinearSet SetFactory SetFamily.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization RealizeOwned ObjectCall SetStorage SetState Collections.
From SnakeEyes.Runtime Require Import Mutation Length HashInteger SetCount FactoryCount.
From SnakeEyes.Iris Require Import Allocation SequenceStorage DictStorage SetFactory FactoryRun
  FactoryCount.

Definition example_classes : set_classes nat := SetClasses 1 2 ltac:(done).

(* One reservation, two distinct exception instances. The second
   constructor encounters exhaustion. Its error can be observed and
   cleared without invalidating the first result or changing its class. *)
Section Example.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_mapG Σ nat (set_entry nat),
    !ghost_varG Σ (option nat)}.
  Variable base : collection_model (set_world nat) nat nat.
  Local Notation classes := example_classes.
  Local Notation hash := (integer_hash domain64 0).
  Local Notation model := (family classes hash 5 3 4).

  Lemma bootstrap :
    ⊢ |==> ∃ γ η κ ζ δ w, reservation γ η κ ζ classes 5 δ 3 w None ∗ root γ 4.
  Proof.
    iMod (new_interpreter_class 0) as (γ) "[Hs Hclass]".
    iDestruct (initial_class_fact with "Hs Hclass") as %Hc.
    iMod (allocate_initialized _ _ _ 1 0 (ClassBases []) with "Hs") as "[Hs Hm]".
    { done. } { done. } { intros y. by rewrite elem_of_nil. }
    iDestruct (initial_class_fact with "Hs Hclass") as %Hc1.
    iMod (allocate_initialized _ _ _ 2 0 (ClassBases []) with "Hs") as "[Hs Hf]".
    { done. } { done. } { intros y. by rewrite elem_of_nil. }
    iDestruct (initial_class_fact with "Hs Hclass") as %Hc2.
    iMod (allocate_initialized _ _ _ 3 0 Ordinary with "Hs") as "[Hs He]"; [done|done|done|].
    iDestruct (initial_class_fact with "Hs Hclass") as %Hc3.
    iMod (allocate_initialized _ _ _ 4 0 Ordinary with "Hs") as "[Hs Ho]"; [done|done|done|].
    iDestruct (initial_class_fact with "Hs Hm") as %Hm.
    iDestruct (initial_class_fact with "Hs Hf") as %Hf.
    iDestruct (object_lookup with "Hs He") as %He.
    iDestruct (object_lookup with "Hs Ho") as %Ho.
    iMod (root_acquire _ _ _ 3 with "Hs") as "[Hs Hmemory]"; first by eexists.
    iMod (root_acquire _ _ _ 4 with "Hs") as "[Hs Hempty]"; first by eexists.
    iMod (new_sequence_store with "Hs") as (η) "Hs".
    iMod (new_dictionary_store with "Hs") as (κ) "Hs".
    iMod (new_set_store with "Hs") as (ζ) "Hs".
    iMod (ghost_var_alloc (None : option nat)) as (δ) "Hslot".
    iModIntro. iExists γ,η,κ,ζ,δ,_. iFrame "Hempty".
    rewrite /reservation. iSplitR.
    2: { iExists _. rewrite /error_slot. by iFrame. }
    iPureIntro. split; first done. intros []; [exact Hf|exact Hm].
  Qed.

  Lemma create_then_retry (frozen : bool) :
    ⊢ |==> ∃ γ η κ ζ δ w (n : length_value (2^63 - 1)),
      set_runtime γ η κ ζ δ 5 4 w None ∗ root γ 5 ∗ root γ 3 ∗
      ⌜length_Z n = 0%Z /\ count _ w 5 = Some n /\
        table_family model SetTable w 5 /\ (mutable_set model w 5 <-> frozen = false)⌝.
  Proof.
    iMod bootstrap as (γ η κ ζ δ w) "[Hv Hempty]".
    iMod (run_fresh_size γ η κ ζ classes 5 δ 3 base (2^63 - 1) w frozen ltac:(done)
      with "Hv") as (n Hn) "[Hx Hw]".
    set after := allocate classes 5 w frozen.
    iMod (run_exhausted γ η κ ζ classes 5 δ 3 base after (negb frozen)
      with "Hw") as "Hw".
    iPoseProof (graph_probe_spec γ δ SetState.heap (extra γ η κ ζ 5 3) after (Some 3)
      with "Hw") as "H".
    iMod (realize_probe δ tt _ with "H") as (observed) "[-> Hw]".
    iPoseProof (graph_clear_spec γ δ SetState.heap (extra γ η κ ζ 5 3)) as "#Hclear".
    iPoseProof ("Hclear" $! after (Some 3) with "Hw") as "H".
    iMod (GraphIndicator.realize_clear γ δ tt _ with "H") as (u) "H".
    iDestruct "H" as (last Hlast) "Hw". change (last = after) in Hlast. subst last.
    iAssert (set_runtime γ η κ ζ δ 5 3 after None ∗ root γ 4)%I
      with "[Hw Hempty]" as "H".
    { iFrame "Hempty". iExact "Hw". }
    iEval (rewrite exchange_reserve) in "H".
    iDestruct "H" as "[Hw Hmemory]".
    iModIntro. iExists γ,η,κ,ζ,δ,after,n. iFrame. iPureIntro. destruct Hn as [Hn Hcount].
    split; first done. split; first done.
    have Hfresh := fresh_class classes hash 5 w frozen.
    split; first exact (readable _ _ _ _ _ _ _ _ Hfresh).
    destruct frozen.
    - split; last discriminate. by intros Hx; exfalso; exact (immutable _ _ _ _ _ _ _ Hfresh Hx).
    - split; by intros.
  Qed.
End Example.
