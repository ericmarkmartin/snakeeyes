From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length.
From SnakeEyes.Runtime Require Import BuilderProfile.

Section Callbacks.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation state := (graph_runtime objects γ id aux).
  Local Notation check := (typed model γ δ objects aux).
  Local Notation env := (environment Σ (sequence_state Id) Id).
  Implicit Types (x : Id) (w : sequence_state Id) (header : sequence_header Id)
    (family : array_kind) (items : list Id) (Γ : env).
  Local Notation local := (initial γ η).
  Local Notation both := (aliases γ η).
  Local Notation outcome_spec := (postcondition Σ (sequence_state Id) Id).
  Local Notation direct := (Some StoredLength).

  (* A callback can update the slot table while leaving all payloads
     alone. Preserve the payload permission, and establish only the
     slot evidence justified by the result of that callback. *)
  Definition slot_update x header family items before after f :=
    ∀ w, consistent (storage w) ->
      payloads (storage w) !! x = Some (header,Published family items) ->
      slot_evidence w (sequence_class header) before ->
      enabled (hook_action fault f) x w ∧
      ∀ r next, hook_action fault f x w r next ->
        r = Returned tt ∧ storage next = storage w ∧
        slot_evidence next (sequence_class header) after.

  Lemma reconfigure_slots x header family items before :
    slot_update x header family items before None Reconfigure.
  Proof.
    intros w _ _ _. split; first by exists (Returned tt), w.
    by intros r next [-> Heq].
  Qed.

  Lemma install_effective x header family items before k :
    slot_update x header family items before (Some k) (Install k).
  Proof.
    intros w Hvalid Hrow _. split.
    - by exists (Returned tt), (install_slot w x k).
    - intros r next [-> ->]. split; first done.
      exact (install_effect w x header family items _ Hvalid Hrow).
  Qed.

  Lemma slot_operation x header family items before after f (Q : outcome_spec) :
    slot_update x header family items before after f ->
    operation_typed γ δ objects aux (hook_action fault f)
      (both x header family items before) x (call_post (both x header family items after) Q).
  Proof.
    intros Hslot. apply typed_by_update. iIntros (w) "Hx Hw Henv".
    iEval (rewrite (alias_evidence γ η x header family items before w)) in "Henv".
    iDestruct "Henv" as "[Hpub %Hbefore]".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
    destruct (Hslot w Hvalid Hrow Hbefore) as [Hen Hafter]. iSplit; first done.
    iIntros (r next Hr). destruct (Hafter r next Hr) as [-> [Hstorage Hknown]].
    iModIntro. iFrame "Hx". iSplitL "Hw"; first by iApply (state_unchanged _ _ _ _ _ Hstorage).
    rewrite /call_post alias_evidence. by iFrame.
  Qed.

  Lemma slot_callback x header family items before after f (Q : outcome_spec) :
    slot_update x header family items before after f ->
    check (both x header family items after) (ReturnLength 1) Q ->
    check (local x header family items before) (alias_then_length f) Q.
  Proof.
    intros Hslot Hnext. eapply TyCopy with (x := x); first done.
    eapply TyCall with (x := x) (Δ := both x header family items after);
      [done|done| |exact Hnext].
    by apply slot_operation.
  Qed.

  Lemma preserved_slot x header family items :
    (Z.of_nat (length items) <= limit)%Z ->
    check (local x header family items direct) (alias_then_length Keep)
      (observed (λ r, r = Returned (Z.of_nat (length items)))).
  Proof.
    intros Hbound. eapply slot_callback with (after := direct).
    - intros w _ _ Hslot. split; first by exists (Returned tt), w.
      by intros r next [-> ->].
    - by apply exact_length.
  Qed.

  Lemma replaced_slot x header items n :
    (Z.of_nat n <= limit)%Z ->
    check (local x header TuplePayload items direct) (alias_then_length (Install (Override n)))
      (observed (λ r, r = Returned (Z.of_nat n))).
  Proof.
    intros Hbound. eapply slot_callback with (after := Some (Override n)).
    - apply install_effective.
    - by apply exact_length.
  Qed.

  Lemma unknown_slot x header items :
    check (local x header TuplePayload items direct) (alias_then_length Reconfigure)
      (observed (bounded limit)).
  Proof.
    eapply slot_callback with (after := None).
    - apply reconfigure_slots.
    - by apply unknown_length with (x := x).
  Qed.

  (* y is an alias of x, so y.append(y) creates a self-reference and
     changes the very payload inspected later through x. *)
  Lemma append_operation x header items (Q : outcome_spec) :
    operation_typed γ δ objects aux (hook_action fault AppendSelf)
      (both x header ListPayload items direct) x
      (call_post (both x header ListPayload (items ++ [x]) direct) Q).
  Proof.
    apply typed_by_update. iIntros (w) "Hx Hw Henv".
    iEval (rewrite (alias_evidence γ η x header ListPayload items direct w)) in "Henv".
    iDestruct "Henv" as "[Hpub %Hslot]".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow]. iSplit.
    { iPureIntro. exists (Returned tt), (append_self w x header items), header, items. done. }
    iIntros (r next Hr). destruct Hr as (hdr & xs & Hrow' & -> & ->).
    rewrite Hrow in Hrow'. injection Hrow' as <- <-.
    iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "(Hs & Hfault & _)".
    set profile := BuilderProfile (λ _, sequence_class header) (λ _, limit) (λ _, fault) (λ _, fault).
    iMod (append_list (builder_effects profile) γ η (storage w) rs x header items x
      with "Hs Hpub Hx") as "(Hs & Hpub & Hx & _)".
    iModIntro. iFrame "Hx". iSplitL "Hs Hfault".
    - rewrite state_store. iExists rs. by iFrame.
    - rewrite /call_post alias_evidence. by iFrame.
  Qed.

  Lemma append_alias x header items :
    (Z.of_nat (length (items ++ [x])) <= limit)%Z ->
    check (local x header ListPayload items direct) (alias_then_length AppendSelf)
      (observed (λ r, r = Returned (Z.of_nat (length (items ++ [x]))))).
  Proof.
    intros Hbound. eapply TyCopy with (x := x); first done.
    eapply TyCall with (x := x) (Δ := both x header ListPayload (items ++ [x]) direct);
      [done|done| |by apply exact_length].
    apply append_operation.
  Qed.

  (* No normal continuation can be reached after this hook. The
     exceptional edge carries the newly installed pending root. *)
  Lemma abort_alias x header family items :
    check (local x header family items direct) (alias_then_length AbortCall)
      (observed (λ r, r = Raised fault)).
  Proof.
    eapply TyCopy with (x := x); first done.
    eapply TyCall with (x := x) (Δ := [(x,unknown);(x,λ _ _, False%I)]); [done|done| |].
    - apply typed_by_update. iIntros (w) "Hx Hw _". iSplit.
      { iPureIntro. by exists (Raised fault), w. }
      iIntros (out after [-> ->]). iMod (raise_fault with "Hw") as "Hw". by iFrame.
    - eapply TyLength with (x := x); first done.
      apply typed_by_update. by iIntros (w) "_ _ (_ & [] & _)".
  Qed.
End Callbacks.
