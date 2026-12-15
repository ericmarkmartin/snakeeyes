From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Items Initialization ReturnObject ReturnResources ReturnTyping ReturnCalls ReturnSafety ReturnUpdate
  ReturnSequences ListEdits ListTransfer TransferStorage ListPop.
From iris.program_logic Require Import adequacy.

(* The callback is specialized to deletion by a half-open interval.
   The direct item read, callback and return are ordinary instructions. *)
Definition pop_at n := read_update_return n (cut_one n).

Section Erase.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable fault : Id.
  Variable fallible : bool.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x y : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable k : option length_slot.
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation frame xs := (loaded γ η y x header ListPayload xs k).

  (* The returned item is already rooted. The temporary roots owned
     by transfer_store can be released even if the removed range
     contains it several times, or if x and y are identical. *)
  Lemma erase_operation range (Q : postcondition Σ (sequence_state Id) Id) :
    (fallible = true -> ∀ w, evidence (frame items) w -∗ Q w (Raised fault)) ->
    operation_typed γ δ objects aux (erase_action fault fallible range) (frame items) x
      (call_post (frame (transfer_items (cut_range range) items [])) Q).
  Proof.
    intros Hfail. apply typed_by_update. iIntros (w) "Hx Hw Henv".
    iEval (rewrite loaded_evidence) in "Henv". iDestruct "Henv" as "[Hpub %Hslot]".
    iDestruct (observe_sequence with "Hw Hpub") as %[_ Hrow].
    have Hcases := erase_exact fault fallible range x w header items.
    iSplit.
    { iPureIntro. exists (Returned tt), (edit_state w x header (transfer_items (cut_range range) items [])).
      by apply (Hcases _ _ Hrow); left. }
    iIntros (out after Hstep). apply (Hcases _ _ Hrow) in Hstep as [[-> ->]|[Herr [-> ->]]].
    - iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "(Hs & Hfault & _)".
      have Hnil : items_live (storage w) [] by intros z; rewrite elem_of_nil.
      iMod (transfer_store γ η (storage w) rs x header items (cut_range range) [] Hnil
        with "Hs Hpub") as "[Hs Hpub]".
      iModIntro. iFrame "Hx". iSplitL "Hs Hfault".
      + rewrite state_store. iExists rs. by iFrame.
      + rewrite /call_post loaded_evidence. by iFrame.
    - iMod (raise_fault with "Hw") as "Hw". iModIntro. iFrame "Hx Hw".
      iApply (Hfail Herr). rewrite loaded_evidence. by iFrame.
  Qed.
End Erase.

Section Pop.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable fallible : bool.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Local Notation active := (erase_model limit fault fallible).
  Local Notation changed := (without_item items n).
  Local Notation accepts := (pop_outcome fault fallible items n).
  Local Notation post := (update_post x header items changed accepts).

  Definition pop_contents (w : sequence_state Id) xs :=
    payloads (storage w) !! x = Some (header,Published ListPayload xs) ∧
    object_at (objects w) x (sequence_record header (Published ListPayload xs)) ∧
    slots w !! sequence_class header = Some StoredLength.

  Definition pop_exit w out :=
    match out with
    | Returned y => ∃ prefix suffix, items = prefix ++ y :: suffix ∧
        Z.of_nat (length prefix) = n ∧ S (length (prefix ++ suffix)) = length items ∧
        pop_contents w (prefix ++ suffix)
    | Raised e => e = fault ∧ (at_index items n = None ∨ fallible = true) ∧
        pop_contents w items
    end.

  Lemma pop_effect w out :
    update_exit x header items changed accepts w out -> pop_exit w out.
  Proof.
    intros [Hanswer Hstore]. rewrite /pop_outcome /item_result in Hanswer.
    destruct out as [y|e].
    - destruct (at_index items n) as [z|] eqn:Hy; last naive_solver.
      have -> : y = z by naive_solver.
      destruct (without_item_parts _ _ _ Hy) as (l & r & Hitems & Hlen & Hcut & Hcount).
      exists l, r. rewrite -Hcut. done.
    - split; last split; try done; destruct (at_index items n); naive_solver.
  Qed.

  Context (Σ : gFunctors) `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.

  Lemma pop_typed k γ η δ :
    object_typed active γ δ objects (sequence_extra fault γ η)
      (initial γ η x header ListPayload items k) [] (pop_at n) (post γ η k).
  Proof.
    eapply (read_update_typed active fault x header items changed n accepts); [done|by left|].
    intros y token Hy. apply erase_operation. intros Hfail w.
    rewrite loaded_evidence /on_raise /update_post /=.
    iIntros "$". iPureIntro. by right.
  Qed.

  Context `{!invGpreS Σ}.

  Lemma pop_safety_with h (P : sequence_state Id -> api_result Id Id -> Prop) :
    heap_closed h -> object_at h x (sequence_record header (Published ListPayload items)) ->
    live h fault ->
    (∀ w out, update_exit x header items changed accepts w out -> P w out) ->
    adequate (Λ := palladium (return_model active)) NotStuck
      (Running [x] (pop_at n)) ((sequence_start h x header ListPayload items,None),None)
      (object_exit objects P).
  Proof.
    intros Hclosed Hx Hfault HP.
    eapply (sequence_returns fault h x header ListPayload items Σ active)
      with (Q := λ γ η, post γ η (Some StoredLength)); [done|done|done|apply pop_typed|].
    iIntros (γ η w out) "Hw _ HQ".
    iDestruct (update_post_exit fault x header items changed accepts with "Hw HQ") as %Hexit.
    by iPureIntro; apply HP.
  Qed.

  Theorem pop_safety h :
    heap_closed h -> object_at h x (sequence_record header (Published ListPayload items)) ->
    live h fault ->
    adequate (Λ := palladium (return_model active)) NotStuck
      (Running [x] (pop_at n)) ((sequence_start h x header ListPayload items,None),None)
      (object_exit objects pop_exit).
  Proof.
    intros Hclosed Hx Hfault. eapply pop_safety_with; [done|done|done|apply pop_effect].
  Qed.
End Pop.

(* Every alternative in the report is reachable. The status is the
   scalar return convention, while the identity goes through the
   object channel on success or the error indicator on failure. *)
Section Traces.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable fallible : bool.
  Variable x : Id.
  Variable w : sequence_state Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Implicit Types (out : api_result Id Id).
  Local Notation active := (erase_model limit fault fallible).
  Local Notation changed := (without_item items n).

  Definition pop_cost out :=
    match at_index items n, out with
    | None, _ => 1
    | Some _, Raised _ => 2
    | Some _, Returned _ => 4
    end.

  Definition pop_after out :=
    match out with
    | Returned _ => edit_state w x header changed
    | Raised _ => w
    end.

  Lemma realize_pop_as {Slot F} (model : runtime_model (sequence_state Id) Id Slot F)
      requested f out :
    payloads (storage w) !! x = Some (header,Published ListPayload items) ->
    (∀ r after, read_payload model requested x w r after <-> item_action fault n x w r after) ->
    (∀ r after, invoke_callback model f x w r after <->
      erase_action fault fallible (cut_one n) x w r after) ->
    pop_outcome fault fallible items n out ->
    nsteps (Λ := palladium (return_model model)) (pop_cost out)
      ([Running [x] (read_update_return requested f)], ((w,None),None)) []
      ([Finished (result_status out)], ((pop_after out,result_channel out),pending_error out)).
  Proof.
    intros Hrow Hread Herase Hout.
    have Hget : read_payload model requested x w (item_result fault items n) w.
    { apply Hread. by apply (item_exact _ _ _ _ _ _ _ _ _ Hrow). }
    rewrite /pop_outcome /item_result in Hout. rewrite /item_result in Hget. rewrite /pop_cost.
    destruct (at_index items n) as [y|] eqn:Hy.
    - destruct Hout as [->|[Hfail ->]].
      + eapply read_update_steps_at with (y := y) (out := Returned tt) (after := edit_state w x header changed).
        * exact Hget.
        * apply Herase. by apply (erase_exact fault fallible (cut_one n) x w header items _ _ Hrow); left.
        * by apply return_object_steps.
      + eapply read_update_steps_at with (y := y) (out := Raised fault) (after := w).
        * exact Hget.
        * apply Herase. by apply (erase_exact fault fallible (cut_one n) x w header items _ _ Hrow); right.
        * by constructor.
    - have -> : out = Raised fault by naive_solver.
      by apply read_update_miss_at.
  Qed.

  Theorem realize_pop out :
    payloads (storage w) !! x = Some (header,Published ListPayload items) ->
    pop_outcome fault fallible items n out ->
    nsteps (Λ := palladium (return_model active)) (pop_cost out)
      ([Running [x] (pop_at n)], ((w,None),None)) []
      ([Finished (result_status out)], ((pop_after out,result_channel out),pending_error out)).
  Proof.
    intros Hrow. apply (realize_pop_as active n (cut_one n)); done.
  Qed.
End Traces.
