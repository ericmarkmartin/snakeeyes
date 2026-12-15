From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number HashInteger SequenceStorage
  DictStorage SetRemoval SetStorage SetPrefix LinearSet.
From SnakeEyes.Iris Require Import Contract Ownership Allocation SequenceStorage DictStorage
  SetStorage GraphIndicator GraphRoots SetState SetCycle.

(* The reserve object is also used as the second colliding key.
   Its caller root, the reserve, the set edge and the indicator are
   distinct resources, even though their object identity coincides. *)
Example set_lifetime `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_mapG Σ nat (set_entry nat),
    !ghost_varG Σ (option nat)} :
  ⊢ |==> ∃ γ η κ ζ δ w, set_runtime γ η κ ζ δ 2 3 w None ∗
    root γ 2 ∗ root γ 1 ∗ root γ 1 ∗ root γ 3 ∗ root γ 4 ∗
    ⌜valid (integer_hash domain64 0) 2 w 2 /\ stored_keys w 2 = Some []⌝.
Proof.
  iMod (new_interpreter_class 0) as (γ) "[Hs Hclass]".
  iDestruct (initial_class_fact with "Hs Hclass") as %Hc.
  iMod (allocate_initialized _ _ _ 1 0 Ordinary with "Hs") as "[Hs Hk]"; [done|done|done|].
  iDestruct (initial_class_fact with "Hs Hclass") as %Hc1.
  iMod (allocate_initialized _ _ _ 3 0 Ordinary with "Hs") as "[Hs He]"; [done|done|done|].
  iDestruct (initial_class_fact with "Hs Hclass") as %Hc2.
  iMod (allocate_initialized _ _ _ 4 0 Ordinary with "Hs") as "[Hs Hn]"; [done|done|done|].
  iDestruct (initial_class_fact with "Hs Hclass") as %Hc3.
  iDestruct (object_lookup with "Hs Hk") as %Hk.
  iDestruct (object_lookup with "Hs He") as %He.
  iDestruct (object_lookup with "Hs Hn") as %Hn.
  iMod (root_acquire _ _ _ 1 with "Hs") as "[Hs Hkey]"; first by eexists.
  iMod (root_acquire _ _ _ 3 with "Hs") as "[Hs Hother]"; first by eexists.
  iMod (root_acquire _ _ _ 3 with "Hs") as "[Hs Hexc]"; first by eexists.
  iMod (root_acquire _ _ _ 4 with "Hs") as "[Hs Hnegative]"; first by eexists.
  iMod (new_sequence_store with "Hs") as (η) "Hs".
  iMod (new_dictionary_store with "Hs") as (κ) "Hs".
  iMod (new_set_store with "Hs") as (ζ) "Hs".
  iMod (allocate_set _ _ _ _ _ _ 2 0 with "Hs") as "(Hs & Hset & Hx & _)"; [done|done|].
  iMod (ghost_var_alloc (None : option nat)) as (δ) "Hslot".
  set h := integer_hash domain64 0.
  iAssert (∃ w, set_runtime γ η κ ζ δ 2 3 w None ∗
    ⌜valid h 2 w 2 /\ members (table w 2) = []⌝)%I with "[Hs Hset Hslot Hexc]" as "Hw".
  { iDestruct (set_lookup with "Hs Hset") as %Hrow.
    iExists _. iSplitL.
    - rewrite state_storage. iExists _,_,_. rewrite /error_slot. by iFrame.
    - iPureIntro. split.
      + eapply valid_target; [exact Hrow|apply empty_prefix].
      + by rewrite /table (known_current _ _ _ _ Hrow). }
  iDestruct "Hw" as (w) "[Hw [%Hvalid %Hempty]]".
  iMod (collide_then_clear γ η κ ζ δ 2 3 h 4 w 2 1 3 Hvalid Hempty ltac:(done)
    with "Hx Hkey Hother Hw") as (empty) "(Hx & Hkey & Hother & Hw & %Hcleared)".
  destruct Hcleared as [Hvalid1 [Hempty1 _]].
  iMod (duplicate_then_discard γ η κ ζ δ 2 3 h 4 empty 2 1 Hvalid1 Hempty1
    with "Hx Hkey Hw") as (hole test found missing) "(Hx & Hkey & Hw & %Hdiscarded)".
  destruct Hdiscarded as [Hvalid2 [Hempty2 [-> [-> ->]]]].
  iMod (pop_twice γ η κ ζ δ 2 3 h 4 hole 2 1 Hvalid2 Hempty2
    with "Hx Hkey Hw") as (last) "(Hx & Hkey & Hnew & Hw & %Hfinal)".
  destruct Hfinal as [Hvalid3 Hempty3].
  iPoseProof (graph_probe_spec γ δ heap (extra γ η κ ζ 2 3) last (Some 3) with "Hw") as "H".
  iMod (realize_probe δ tt _ with "H") as (observed) "[-> Hw]".
  iPoseProof (graph_clear_spec γ δ heap (extra γ η κ ζ 2 3)) as "#Hclear".
  iPoseProof ("Hclear" $! last (Some 3) with "Hw") as "H".
  iMod (realize_clear γ δ tt _ with "H") as (u) "H".
  iDestruct "H" as (after Hafter) "Hw". change (after = last) in Hafter. subst after.
  iModIntro. iExists γ,η,κ,ζ,δ,last. iFrame. iPureIntro.
  split; first exact Hvalid3. destruct Hvalid3 as [_ [[[header p] Hrow] _]].
  rewrite /table (known_current _ _ _ _ Hrow) in Hempty3.
  by rewrite /stored_keys /stored_set Hrow /= /values Hempty3.
Qed.
