From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Length Truth Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership Size Truth Publication SequenceStorage SequenceClear.
From SnakeEyes.Palladium Require Import Language Binding Sequences Length Retention TruthTest DrainProfile.

Section SharedDispatch.
  Context {Slot F : Type} `{Countable Id}.
  Variable m : runtime_model (sequence_state Id) Id Slot F.
  Context {Σ : gFunctors}.
  Variable runtime : sequence_state Id -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.

  (* Reuse both progress and the update from the length contract.
     This applies only when truth has no independent boolean method
     and consults exactly the same effective slot as length. *)
  Lemma supports_count_question :
    supports_action (size_action m) runtime hold -∗
    supports_action (count_question m tt) runtime hold.
  Proof.
    iIntros "#Hsize !>" (x w) "Hx Hw".
    destruct (lookup_length m w x) as [k|] eqn:Hk.
    - have Hroute : select_truth (count_slots m w x) = LengthSlot k
        by rewrite /count_slots Hk.
      have Htest := count_edge (count_slots m) no_boolean_method (invoke_length m)
        x w k.
      iDestruct ("Hsize" with "Hx Hw") as "[%Hprogress Hnext]". iSplit.
      + iPureIntro. destruct Hprogress as (value & next & Hstep).
        exists (length_truth value), next. apply (Htest _ _ Hroute).
        exists value. split; last done. exact (known_slot Hk Hstep).
      + iIntros (r after Hstep). apply (Htest _ _ Hroute) in Hstep as (value & Ha & ->).
        have Hsame : pending_error (length_truth value) = pending_error value by destruct value.
        rewrite Hsame. iApply "Hnext". iPureIntro. by eapply Dispatch.
    - have Hroute : select_truth (count_slots m w x) = DefaultTrue
        by rewrite /count_slots Hk.
      have Htest := default_edge (count_slots m) no_boolean_method (invoke_length m) x w.
      iSplit.
      + iPureIntro. exists (Returned true), w. by apply (Htest _ _ Hroute).
      + iIntros (r after Hstep). apply (Htest _ _ Hroute) in Hstep as [-> ->]. by iFrame.
  Qed.
End SharedDispatch.

Section Ownership.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable fault x : Id.
  Variable hd : sequence_header Id.
  Local Notation row w items :=
    (sequence_type γ η hd ListPayload items (Some StoredLength) w x).
  Local Notation core := (graph_runtime objects γ id (sequence_extra fault γ η)).

  (* Put one exclusive row behind the runtime interface. Caller
     handles need only keep an independent occurrence of a root. *)
  Definition drain_extra w err :=
    (sequence_extra fault γ η w err ∗ ∃ items, row w items)%I.
  Local Notation runtime := (graph_runtime objects γ id drain_extra).

  Lemma drain_resources w err :
    runtime w err ⊣⊢ core w err ∗ ∃ items, row w items.
  Proof. by rewrite /graph_runtime /drain_extra assoc. Qed.

  Lemma drain_observe w err :
    runtime w err -∗ ⌜∃ items, drain_input x hd w items⌝.
  Proof.
    rewrite drain_resources state_store.
    iIntros "[Hs Hrow]". iDestruct "Hs" as (rs) "[Hs _]".
    iDestruct "Hrow" as (items) "[Hpub %Hslot]".
    iDestruct (payload_lookup with "Hs Hpub") as %Hlookup.
    iDestruct "Hs" as "[%Hvalid _]". iPureIntro. by exists items.
  Qed.

  Lemma drain_raise w :
    runtime w None ==∗ runtime w (Some fault).
  Proof.
    rewrite !drain_resources. iIntros "[Hw $]". by iApply raise_fault.
  Qed.

  (* Detach the old payload before dropping its edges, including
     repeated occurrences of x. The direct hook of this profile
     performs no additional callbacks while releasing those edges. *)
  Lemma drain_clear w :
    runtime w None ==∗ runtime (clear_payload w x hd) None.
  Proof.
    rewrite !drain_resources !state_store.
    iIntros "[Hs Hrow]". iDestruct "Hs" as (rs) "(Hs & Hfault & _)".
    iDestruct "Hrow" as (items) "[Hpub %Hslot]".
    iMod (detach_list with "Hs Hpub") as "(Hs & Hpub & Hrefs & _)".
    iMod (finish_items with "Hs Hrefs") as "Hs".
    iModIntro. iSplitL "Hs Hfault".
    - iExists rs. by iFrame.
    - iExists []. rewrite /sequence_type. by iFrame.
  Qed.

  Context {Slot F : Type}.
  Variable m : runtime_model (sequence_state Id) Id Slot F.
  Hypothesis profile : reads_then_clears m fault x hd.

  Theorem supports_saved_count :
    ⊢ supports_action (size_action m) runtime (root γ).
  Proof.
    iIntros "!>" (y w) "Hy Hw".
    iDestruct (drain_observe with "Hw") as %(items & Hready).
    destruct (decide (y = x)) as [->|Hne].
    - have Hstep := draining_size m fault x hd profile w items Hready.
      set value := drain_count (maximum m) fault items.
      iSplit.
      + iPureIntro. exists value, (drain_after x hd w value). by apply Hstep.
      + iIntros (r after Ha). apply Hstep in Ha as [-> ->]. iFrame "Hy".
        rewrite /drain_count /checked_length. destruct (decide _).
        * by iApply drain_clear.
        * by iApply drain_raise.
    - have Hstep := other_size m fault x hd profile w items Hready y.
      iSplit.
      + iPureIntro. exists (Raised fault), w. by apply Hstep.
      + iIntros (r after Ha). apply (Hstep _ _ Hne) in Ha as [-> ->].
        iFrame "Hy". by iApply drain_raise.
  Qed.

  Context `{!ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable δ : gname.
  Local Notation state := (physical δ runtime).
  Local Notation receiver := (logical_handle (root γ)).

  Theorem saved_size_contract :
    ⊢ generic_size_spec (maximum m) (lookup_length m) (missing_length m) (invoke_length m)
      state receiver (length_entry m δ).
  Proof. iApply implement_length. iApply supports_saved_count. Qed.

  Theorem saved_truth_contract :
    ⊢ generic_truth_spec (count_slots m) no_boolean_method (invoke_length m)
      state receiver (truth_entry (count_slots m) no_boolean_method (invoke_length m) δ).
  Proof.
    iApply implement_truth_entry. iApply supports_count_question. iApply supports_saved_count.
  Qed.
End Ownership.
