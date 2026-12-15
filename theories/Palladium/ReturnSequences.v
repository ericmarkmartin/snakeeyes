From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Items Retention Initialization ReturnObject ReturnResources ReturnTyping ReturnCalls ReturnSafety ReturnUpdate.
From iris.program_logic Require Import adequacy.

Definition sequence_start_with `{Countable Id} slot (h : object_heap Id) x header family items :=
  SequenceState (storage (sequence_start h x header family items)) {[sequence_class header := slot]}.

Section Bootstrap.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable h : object_heap Id.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Local Notation model := (sequence_model limit fault).
  Local Notation start := (sequence_start h x header family items).
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.

  Theorem sequence_returns_with {Slot F} (active : runtime_model (sequence_state Id) Id Slot F)
      slot body
      (Q : object_names -> gname -> sequence_state Id -> api_result Id Id -> iProp Σ)
      (P : sequence_state Id -> api_result Id Id -> Prop) :
    heap_closed h -> object_at h x (sequence_record header (Published family items)) ->
    live h fault ->
    (∀ γ η δ, object_typed active γ δ objects (sequence_extra fault γ η)
      (initial γ η x header family items (Some slot)) [] body (Q γ η)) ->
    (∀ γ η after out,
      graph_runtime objects γ id (sequence_extra fault γ η) after (pending_error out) -∗
      caller_owns γ out -∗ Q γ η after out -∗ ⌜P after out⌝) ->
    adequate (Λ := palladium (return_model active)) NotStuck
      (Running [x] body) ((sequence_start_with slot h x header family items,None),None) (object_exit objects P).
  Proof.
    intros Hclosed Hx Hfault Htyped Hpost. apply (object_adequacy active objects Σ); first done.
    iIntros (δ). iMod (bootstrap_sequence fault h x header family items Σ Hclosed Hx Hfault)
      as (γ η) "(Hroots & Hw & Henv)".
    (* Graph and payload resources only depend on the storage. The
       initial slot table is a separate part of the machine world. *)
    set initial_world := sequence_start_with slot h x header family items.
    iAssert (graph_runtime objects γ id (sequence_extra fault γ η) initial_world None)
      with "[Hw]" as "Hw"; first done.
    iAssert (evidence (initial γ η x header family items (Some slot)) initial_world)
      with "[Henv]" as "Henv".
    { iEval (rewrite /evidence /initial big_sepL_singleton /= /sequence_type) in "Henv".
      iDestruct "Henv" as "[Hpub _]".
      rewrite /evidence /initial big_sepL_singleton /= /sequence_type.
      iFrame. iPureIntro. by rewrite /slot_evidence /= lookup_singleton_eq. }
    iModIntro. iExists γ, (sequence_extra fault γ η),
      (initial γ η x header family items (Some slot)), (Q γ η).
    iFrame "Hroots Hw Henv". iSplit; first done. iSplit; first by iPureIntro; apply Htyped.
    iIntros (after out) "Hr Hown HQ".
    by iApply (Hpost γ η after out with "Hr Hown HQ").
  Qed.

  Theorem sequence_returns {Slot F} (active : runtime_model (sequence_state Id) Id Slot F)
      body
      (Q : object_names -> gname -> sequence_state Id -> api_result Id Id -> iProp Σ)
      (P : sequence_state Id -> api_result Id Id -> Prop) :
    heap_closed h -> object_at h x (sequence_record header (Published family items)) ->
    live h fault ->
    (∀ γ η δ, object_typed active γ δ objects (sequence_extra fault γ η)
      (initial γ η x header family items (Some StoredLength)) [] body (Q γ η)) ->
    (∀ γ η after out,
      graph_runtime objects γ id (sequence_extra fault γ η) after (pending_error out) -∗
      caller_owns γ out -∗ Q γ η after out -∗ ⌜P after out⌝) ->
    adequate (Λ := palladium (return_model active)) NotStuck
      (Running [x] body) ((start,None),None) (object_exit objects P).
  Proof. apply (sequence_returns_with active StoredLength). Qed.

  Theorem sequence_object_adequacy body
      (Q : object_names -> gname -> sequence_state Id -> api_result Id Id -> iProp Σ)
      (P : sequence_state Id -> api_result Id Id -> Prop) :
    heap_closed h -> object_at h x (sequence_record header (Published family items)) ->
    live h fault ->
    (∀ γ η δ, object_typed model γ δ objects (sequence_extra fault γ η)
      (initial γ η x header family items (Some StoredLength)) [] body (Q γ η)) ->
    (∀ γ η after out,
      graph_runtime objects γ id (sequence_extra fault γ η) after (pending_error out) -∗
      caller_owns γ out -∗ Q γ η after out -∗ ⌜P after out⌝) ->
    adequate (Λ := palladium (return_model model)) NotStuck
      (Running [x] body) ((start,None),None) (object_exit objects P).
  Proof. apply (sequence_returns model). Qed.
End Bootstrap.

(* Transfer the selected item to the caller, clearing its container
   before the return. A failed read skips both clear and publication. *)
Definition take_item (n : Z) : code (result_call hook) :=
  read_update_return n ClearList.

Definition remaining_items {Id} (items : list Id) (out : api_result Id Id) :=
  match out with Returned _ => [] | Raised _ => items end.

Section Take.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Local Notation model := (sequence_model limit fault).
  Local Notation contents := (remaining_items items).
  Local Notation answer := (item_result fault items n).
  Local Notation cls := (sequence_class header).
  Implicit Types (w : sequence_state Id) (out : api_result Id Id) (k : option length_slot).

  Definition take_exit (expected : api_result Id Id) w out :=
    out = expected ∧
    payloads (storage w) !! x = Some (header,Published ListPayload (contents out)) ∧
    object_at (objects w) x (sequence_record header (Published ListPayload (contents out))) ∧
    slots w !! cls = Some StoredLength.

  Context (Σ : gFunctors) `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.

  Definition taken k γ η w out : iProp Σ :=
    (⌜out = answer⌝ ∗ published γ η x 1 header ListPayload (contents out) ∗
      ⌜slot_evidence w cls k⌝)%I.

  Lemma take_typed k γ η δ :
    object_typed model γ δ objects (sequence_extra fault γ η)
      (initial γ η x header ListPayload items k) [] (take_item n) (taken k γ η).
  Proof.
    eapply (read_update_typed model fault x header items [] n (λ out, out = answer)); [done|done|].
    intros y token Hy. apply clear_operation.
  Qed.

  Context `{!invGpreS Σ}.

  Theorem take_safety h :
    heap_closed h -> object_at h x (sequence_record header (Published ListPayload items)) ->
    live h fault ->
    adequate (Λ := palladium (return_model model)) NotStuck
      (Running [x] (take_item n)) ((sequence_start h x header ListPayload items,None),None)
      (object_exit objects (take_exit answer)).
  Proof.
    intros Hclosed Hx Hfault.
    eapply (sequence_object_adequacy limit fault h x header ListPayload items Σ)
      with (Q := taken (Some StoredLength)); [done|done|done|apply take_typed|].
    iIntros (γ η w out) "Hw _ HQ".
    by iApply (update_post_exit fault x header items [] (λ out, out = answer) with "Hw HQ").
  Qed.
End Take.

(* These executions give concrete terminating witnesses in addition
   to the universal safety and postcondition above. *)
Section Steps.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault x : Id.
  Variable w : sequence_state Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Hypothesis Hrow : payloads (storage w) !! x = Some (header,Published ListPayload items).
  Local Notation model := (sequence_model limit fault).
  Local Notation lang := (palladium (return_model model)).
  Local Notation start := (([Running [x] (take_item n)], ((w,None),None))).

  Lemma take_steps_hit y :
    at_index items n = Some y ->
    nsteps (Λ := lang) 4 start []
      ([Finished (Returned 0%Z)], ((clear_payload w x header,Some y),None)).
  Proof.
    intros Hhit. eapply (read_update_hit model ClearList fault x w header items n);
      [done|done|done|by exists header, items].
  Qed.

  Lemma take_steps_miss :
    at_index items n = None ->
    nsteps (Λ := lang) 1 start [] ([Finished (Raised fault)], ((w,None),Some fault)).
  Proof.
    by apply (read_update_miss model ClearList fault x w header items n).
  Qed.
End Steps.
