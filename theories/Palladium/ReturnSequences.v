From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Items Retention Initialization ReturnObject ReturnResources ReturnTyping ReturnCalls ReturnSafety.
From iris.program_logic Require Import adequacy.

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
  Proof.
    intros Hclosed Hx Hfault Htyped Hpost. apply (object_adequacy active objects Σ); first done.
    iIntros (δ). iMod (bootstrap_sequence fault h x header family items Σ Hclosed Hx Hfault)
      as (γ η) "(Hroots & Hw & Henv)".
    iModIntro. iExists γ, (sequence_extra fault γ η),
      (initial γ η x header family items (Some StoredLength)), (Q γ η).
    iFrame "Hroots Hw Henv". iSplit; first done. iSplit; first by iPureIntro; apply Htyped.
    iIntros (after out) "Hr Hown HQ".
    by iApply (Hpost γ η after out with "Hr Hown HQ").
  Qed.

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
  BindItem 0 n (Call (Invoke ClearList) 1 (ReturnObject 0)).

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
    eapply return_item with (x := x) (D := λ y, loaded γ η y x header ListPayload items k)
      (P := λ y, at_index items n = Some y); [done| |done|].
    - intros token. apply (item_operation limit). intros Hmiss w.
      rewrite /evidence /initial big_sepL_singleton /= /sequence_type /on_raise /taken
        /item_result Hmiss. by iIntros "$".
    - intros y Hy. eapply return_call with (x := x)
        (Δ := loaded γ η y x header ListPayload [] k); [done|done| |].
      + intros token. apply clear_operation.
      + apply type_return_object with (x := y); first done. intros w.
        rewrite loaded_evidence /taken /item_result Hy. by iIntros "$".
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
    iIntros (γ η w out) "Hw _ (%Hout & Hpub & %Hslot)".
    iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "[Hs _]".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow.
    iDestruct "Hs" as "[%Hok _]". iPureIntro. split; first done. split; first done.
    split; [by apply Hok|done].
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
    intros Hhit.
    eapply (nsteps_l (Λ := lang) _
      _ ([Running [y;x] (Call (Invoke ClearList) 1 (ReturnObject 0))],((w,None),None)) _ [] []).
    - eapply (step_atomic (Λ := lang) _ _ _ _ [] [] []); try done.
      split; first done. split; first done.
      eapply BindItemStep with (x := x) (r := Returned y) (after := (w,None)); first done.
      split; first done. split; last done. apply (item_exact _ _ _ _ _ _ _ _ _ Hrow).
      by rewrite /item_result Hhit.
    - eapply (nsteps_l (Λ := lang) _
        _ ([Running [y;x] (ReturnObject 0)],((clear_payload w x header,None),None)) _ [] []).
      + eapply (step_atomic (Λ := lang) _ _ _ _ [] [] []); try done.
        split; first done. split; first done.
        eapply CallStep with (x := x) (r := Returned tt)
          (after := (clear_payload w x header,None)); first done.
        split; first done. split; last done. by exists header, items.
      + by apply return_object_steps.
  Qed.

  Lemma take_steps_miss :
    at_index items n = None ->
    nsteps (Λ := lang) 1 start [] ([Finished (Raised fault)], ((w,None),Some fault)).
  Proof.
    intros Hmiss. eapply (nsteps_l (Λ := lang) _
      _ ([Finished (Raised fault)], ((w,None),Some fault)) _ [] []); last constructor.
    eapply (step_atomic (Λ := lang) _ _ _ _ [] [] []); try done.
    split; first done. split; first done.
    eapply BindItemStep with (x := x) (r := Raised fault) (after := (w,None)); first done.
    split; first done. split; last done. apply (item_exact _ _ _ _ _ _ _ _ _ Hrow).
    by rewrite /item_result Hmiss.
  Qed.
End Steps.
