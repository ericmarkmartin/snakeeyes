From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number HashInteger SequenceStorage
  DictWalk DictStorage Mutation HashProbe ProbeStorage DictUpdate IdentityTable DictStorageUpdate.
From SnakeEyes.Iris Require Import Contract Effects Ownership SequenceStorage DictStorage
  GraphHandles GraphIndicator GraphRoots Realization DictionaryState HashProbe DictUpdate
  Allocation Mutation WriteLoan DictStorageUpdate DictRealization.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable target exc : Id.
  Context {maximum : Z}.
  Variable common : hash_value maximum.
  Local Notation state := (dictionary_world Id).
  Local Notation hash := (hash_value maximum).
  Local Notation m := (updates target exc common).
  Local Notation runtime := (dictionary_runtime γ η κ δ target exc).
  Local Notation hold := (root γ).

  Lemma perform x key value w :
    allowed target w x ->
    hold x -∗ hold key -∗ OperatorPhase.accepted_ref hold value -∗ runtime w None ==∗
    hold x ∗ hold key ∗ OperatorPhase.accepted_ref hold value ∗
      runtime (result_world w x key value) (pending (response exc w x key value)).
  Proof.
    iIntros (Hvalid) "Hx Hk Hv Hw".
    iPoseProof (storage_update_correct γ η κ δ target exc common) as "#Hwrite".
    iPoseProof ("Hwrite" $! (x,value) key w with "[] [Hx Hv] Hk Hw") as "H".
    { iPureIntro. exact Hvalid. }
    { by iFrame. }
    iMod (realize_storage_update γ η κ δ exc common (x,value,key) _ with "H") as (out) "H".
    iDestruct "H" as (after Hrun) "[[[Hx Hv] Hk] Hw]".
    apply (write_exact target exc common w x key value) in Hrun as [-> ->].
    by iFrame.
  Qed.

  Lemma replace_then_delete x key a b w :
    allowed target w x ->
    hold x -∗ hold key -∗ hold a -∗ hold b -∗ runtime w None ==∗
    ∃ final, hold x ∗ hold key ∗ hold a ∗ hold b ∗ runtime final (Some exc) ∗
      ⌜allowed target final x /\ search_rows final x key = None /\
        (stored_cells w x = Some [] -> stored_cells final x = Some [None])⌝.
  Proof.
    iIntros (Hvalid) "Hx Hk Ha Hb Hw".
    iMod (perform x key (Some a) w Hvalid with "Hx Hk Ha Hw") as "(Hx & Hk & Ha & Hw)".
    set first := result_world w x key (Some a).
    have Hfirst := result_valid _ _ _ key (Some a) Hvalid.
    iMod (perform x key (Some b) first Hfirst with "Hx Hk Hb Hw") as "(Hx & Hk & Hb & Hw)".
    set second := result_world first x key (Some b).
    have Hsecond := result_valid _ _ _ key (Some b) Hfirst.
    have [Hput [Hremove [Hfinal [Hgone Hmiss]]]] := set_then_remove target exc first x key b Hfirst.
    iMod (perform x key None second Hsecond with "Hx Hk [] Hw") as "(Hx & Hk & _ & Hw)";
      first done.
    iEval (rewrite /second Hremove) in "Hw".
    set last := result_world second x key None.
    iMod (perform x key None last Hfinal with "Hx Hk [] Hw") as "(Hx & Hk & _ & Hw)";
      first done.
    have Hsame : result_world last x key None = last.
    { change (search_rows last x key = None) in Hgone. by rewrite /result_world Hgone. }
    change (response exc last x key None = Raised exc) in Hmiss.
    iEval (rewrite Hsame Hmiss) in "Hw". iModIntro. iExists last. iFrame.
    iPureIntro. split; first done. split; first done.
    destruct Hvalid as [_ (header & xs & Hx & _)].
    rewrite /stored_cells Hx. intros [= ->].
    have Hfirstrow := result_rows w x key (Some a) _ _ Hx.
    have Hsecondrow := result_rows first x key (Some b) _ _ Hfirstrow.
    have Hlast := result_rows second x key None _ _ Hsecondrow.
    by rewrite /last Hlast /edit /= /identity_key bool_decide_true //= /identity_key bool_decide_true.
  Qed.
End Storage.


(* Start with a fresh dictionary. Key and value alias on insertion.
   The replacement then creates a cycle back to the receiver itself.
   Removing the edge twice yields a single hole and a pending exception.
   Clearing that indicator releases its own root only. *)
Example self_reference `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_varG Σ (option nat)} :
  ⊢ |==> ∃ γ η κ δ w, dictionary_runtime γ η κ δ 2 3 w None ∗
    root γ 1 ∗ root γ 1 ∗ root γ 2 ∗ root γ 2 ∗
    ⌜stored_cells w 2 = Some [None] /\ stored_entries w 2 = Some []⌝.
Proof.
  iMod (new_interpreter_class 0) as (γ) "[Hs Hclass]".
  iDestruct (initial_class_fact with "Hs Hclass") as %Hc.
  iMod (allocate_initialized _ _ _ 1 0 Ordinary with "Hs") as "[Hs Hk]"; [done|done|done|].
  iDestruct (initial_class_fact with "Hs Hclass") as %Hc1.
  iMod (allocate_initialized _ _ _ 3 0 Ordinary with "Hs") as "[Hs He]"; [done|done|done|].
  iDestruct (initial_class_fact with "Hs Hclass") as %Hc2.
  iDestruct (object_lookup with "Hs Hk") as %Hk.
  iDestruct (object_lookup with "Hs He") as %He.
  iMod (root_acquire _ _ _ 1 with "Hs") as "[Hs Hleft]"; first by eexists.
  iMod (root_acquire _ _ _ 1 with "Hs") as "[Hs Hright]"; first by eexists.
  iMod (root_acquire _ _ _ 3 with "Hs") as "[Hs Hexc]"; first by eexists.
  iMod (new_sequence_store with "Hs") as (η) "Hs".
  iMod (new_dictionary_store with "Hs") as (κ) "Hs".
  iMod (allocate_dictionary _ _ _ _ _ 2 0 with "Hs") as "(Hs & Hd & Hx & _)"; [done|done|].
  iDestruct (dictionary_root_live with "Hs Hx") as %Hlive.
  iMod (acquire_dictionary_root _ _ _ _ _ 2 Hlive with "Hs") as "[Hs Hy]".
  iMod (ghost_var_alloc (None : option nat)) as (δ) "Hslot".
  iAssert (∃ w, dictionary_runtime γ η κ δ 2 3 w None ∗
    ⌜allowed 2 w 2 /\ stored_cells w 2 = Some []⌝)%I with "[Hs Hd Hslot Hexc]" as "Hw".
  { iDestruct (dictionary_lookup with "Hs Hd") as %Hrow.
    iExists _. iSplitL.
    - rewrite state_storage. iExists _,_,_. rewrite /error_slot. by iFrame.
    - iPureIntro. split; last by rewrite /stored_cells Hrow.
      split; first done. exists (SequenceHeader 0 ∅ []), []. split; first done. constructor. }
  iDestruct "Hw" as (w) "[Hw [%Hvalid %Hempty]]".
  iMod (replace_then_delete γ η κ δ 2 3 (integer_hash domain64 0) 2 1 1 2 w Hvalid
    with "Hx Hleft Hright Hy Hw") as (last) "(Hx & Hleft & Hright & Hy & Hw & %Hresult)".
  destruct Hresult as [_ [_ Hpost]]. have Hhole := Hpost Hempty.
  iPoseProof (graph_probe_spec γ δ heap (extra γ η κ 2 3) last (Some 3) with "Hw") as "H".
  iMod (realize_probe δ tt _ with "H") as (observed) "[-> Hw]".
  iPoseProof (graph_clear_spec γ δ heap (extra γ η κ 2 3)) as "#Hclear".
  iPoseProof ("Hclear" $! last (Some 3) with "Hw") as "H".
  iMod (realize_clear γ δ tt _ with "H") as (u) "H".
  iDestruct "H" as (after Hafter) "Hw". change (after = last) in Hafter. subst after.
  iModIntro. iExists γ,η,κ,δ,last. iFrame. iPureIntro. by rewrite /stored_entries Hhole.
Qed.
