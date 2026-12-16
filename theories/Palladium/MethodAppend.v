From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Callbacks Append ActionUpdate SlotProgram MethodEffect MethodRules.

(* In this profile Override serves as the key into the implementation
   table. Only the designated entry changes. The primitive profile
   still treats all other keys as constant methods. *)
Definition replace_override (tag : nat) (f : hook) (answer : Z) (k : length_slot) :=
  match k with
  | Override n => if decide (n = tag) then Some (f,answer) else None
  | StoredLength | RaisingLength => None
  end.

Lemma override_entry tag f answer :
  replace_override tag f answer (Override tag) = Some (f,answer).
Proof. by rewrite /replace_override decide_True. Qed.

Section Methods.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation state := (graph_runtime objects γ id aux).
  Local Notation seq := (sequence_type γ η).
  Local Notation both := (aliases γ η).
  Local Notation op token := (operation_typed γ token objects aux).
  Variable x : Id.
  Variable header : sequence_header Id.
  Implicit Types (items : list Id) (family : array_kind).

  Lemma select_alias family items k w :
    state w None -∗ evidence (both x header family items (Some k)) w -∗
    ⌜effective_slot w x = Some k⌝.
  Proof.
    rewrite alias_evidence. iIntros "Hw [Hpub %Hslot]".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
    destruct (class_from_payload _ _ _ _ _ Hvalid Hrow) as (d & Hd & Hclass).
    iPureIntro. by rewrite /effective_slot Hd Hclass.
  Qed.

  (* Reuse the array contract to get back a single, current payload
     permission. The two argument handles are aliases. *)
  Lemma append_effect token items known (K : sequence_state Id -> api_result unit Id -> iProp Σ) :
    (∀ after r, r = Returned tt ∨ r = Raised fault ->
      seq header ListPayload (contents_after x items r) known after x -∗ K after r) ->
    op token (hook_action fault TryAppendSelf) (both x header ListPayload items known) x K.
  Proof.
    iIntros (Hpost w) "Hx Hw Henv".
    iEval (rewrite (alias_evidence γ η x header ListPayload items known w)) in "Henv".
    iPoseProof (run_self_append fault γ η (self_runtime fault γ η token x) (self_handle x)
      (self_entry fault token) x x w header items known with "[] Henv [] [] [Hx Hw]") as "H".
    - by iIntros (before) "(_ & _ & $)".
    - iApply (self_contract limit).
    - done.
    - done.
    - by iFrame.
    - iApply (run_wand (transition_binding token (hook_action fault TryAppendSelf)) with "H").
      iIntros (out) "H". iDestruct "H" as (after Hact) "(Hseq & _ & _ & Hx & Hw)".
      iExists after. iFrame "Hx Hw". iApply (Hpost after out with "Hseq").
      destruct Hact as (h & ys & _ & [[Hout _]|[Hout _]]); by [left|right].
  Qed.

  Variable tag : nat.
  Variable answer : Z.
  Local Notation method := (replace_override tag TryAppendSelf answer).
  Local Notation active := (effectful_methods model fault method).
  Local Notation known := (Some (Override tag)).
  Local Notation spec := (postcondition Σ (sequence_state Id) Id).

  Definition append_method_post items : spec :=
    λ after out, (∃ r,
      ⌜(r = Returned tt ∨ r = Raised fault) ∧
        out = length_result (method_result limit fault answer r)⌝ ∗
      seq header ListPayload (contents_after x items r) known after x)%I.

  Lemma update_append_method items :
    graph_update γ objects aux (size_action active) (both x header ListPayload items known)
      x (length_post active (append_method_post items)).
  Proof.
    apply operation_update. intros token.
    eapply (method_operation model fault method γ objects aux (raise_fault _ _ _)
      _ x _ (Override tag) TryAppendSelf answer).
    - apply select_alias.
    - apply override_entry.
    - intros inner. apply append_effect. iIntros (after r Hr) "Hseq".
      iExists r. by iFrame.
  Qed.

  Lemma type_append_method items :
    typed active γ δ objects aux (both x header ListPayload items known)
      (ReturnLength 1) (append_method_post items).
  Proof.
    eapply TyLength with (x := x); first done.
    apply typed_by_update. apply update_append_method.
  Qed.

  (* The length contract temporarily takes the entire list permission.
     The returned state does not promise the old contents even if the
     caller sees an exception. *)
  Definition append_method_state w err :=
    (state w err ∗ ∃ items, seq header ListPayload items known w x)%I.
  Definition method_receiver (y : Id) := (⌜y = x⌝ ∗ root γ y)%I.

  Lemma append_method_support :
    ⊢ supports_action (size_action active) append_method_state method_receiver.
  Proof.
    iIntros "!>" (y w) "[-> Hx] [Hw Hseq]". iDestruct "Hseq" as (items) "Hseq".
    iDestruct (update_append_method items w with "Hx Hw [Hseq]") as "[%Hen Hstep]".
    { by rewrite alias_evidence. }
    iSplit; first done. iIntros (out after Hact).
    iMod ("Hstep" $! out after with "[]") as "(Hx & Hw & Hpost)"; first done.
    iDestruct "Hpost" as (r) "[_ Hseq]". iModIntro.
    iSplitL "Hx"; first by iFrame. iFrame "Hw". iExists _. done.
  Qed.

  Theorem append_method_contract :
    ⊢ generic_size_spec limit (lookup_length active) (missing_length active) (invoke_length active)
      (physical δ append_method_state) (logical_handle method_receiver) (length_entry active δ).
  Proof. iApply implement_length. iApply append_method_support. Qed.

  Lemma install_append_method items :
    typed active γ δ objects aux (initial γ η x header ListPayload items (Some StoredLength))
      (alias_then_length (Install (Override tag))) (append_method_post items).
  Proof.
    eapply TyCopy with (x := x); first done.
    eapply TyCall with (x := x) (Δ := both x header ListPayload items known);
      [done|done| |apply type_append_method].
    apply slot_operation. apply install_effective.
  Qed.
End Methods.
