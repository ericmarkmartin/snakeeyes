From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer AbstractCalls Identity IdentityFacts PairAnalysis PairFacts FrameFacts
  FrameAnalysis ObjectAnalysis Items ActionUpdate PairOperations ListEdits EditStorage Unreachable.

Section EditFacts.
  Context {Id : Type}.
  Implicit Types (receivers : duo Id) (op : list_edit side)
    (rows : duo (list Id)) (items : list Id).

  Lemma edit_success_report receivers info op items xs next r :
    predicts_count items (stored_count info) ->
    edit_items (pick receivers) op items = Some xs ->
    edit_report op info next = Some r -> ∃ a, next = Some a ∧ included a r.
  Proof.
    destruct op as [a|n a|n a|]; simpl;
      try (intros _ _ ->; exists r; split; [done|by split]).
    destruct (at_index items n) as [old|] eqn:Hhit; last discriminate.
    intros Hcount _. by eapply read_succeeds.
  Qed.

  Lemma edit_failure_report receivers info op items next r :
    predicts_count items (stored_count info) ->
    edit_items (pick receivers) op items = None ->
    edit_report op info next = Some r -> exceptional r = true.
  Proof.
    destruct op as [a|n a|n a|]; simpl; try discriminate.
    destruct (at_index items n) as [old|] eqn:Hmiss; first discriminate.
    intros Hcount _. by eapply read_fails.
  Qed.

  Lemma edit_counts receivers mode op s rows info xs :
    counts_match rows info ->
    edit_items (pick receivers) op (pick rows s) = Some xs ->
    counts_match (change_one s xs rows) (edit_effect mode op s info).
  Proof.
    intros Hcounts Hhit k. destruct (decide (k = s)) as [->|Hdiff].
    - rewrite /edit_effect /change_one !pick_focus /=. destruct mode; last done.
      have Hcount := Hcounts s. destruct (stored_count _) as [n|]; last done.
      simpl in Hcount. subst n. exact (edit_length _ _ _ _ Hhit).
    - have -> : k = other s by destruct k, s; done.
      rewrite /edit_effect /change_one !pick_other. by apply Hcounts.
  Qed.
End EditFacts.

Section Operations.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable receivers : duo Id.
  Variable headers : duo (sequence_header Id).
  Variable profile : pair_profile.
  Local Notation model := (paired_model limit fault receivers).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation core := (graph_runtime objects γ id aux).
  Local Notation result r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).
  Local Notation classes := (classes_match headers profile).
  Local Notation rec s := (pick receivers s).
  Local Notation hdr s := (pick headers s).
  Local Notation kind s := (pick (families profile) s).
  Implicit Types (ys : list Id) (rows : duo (list Id)) (info : duo facts) (r : report)
    (s : side) (w : sequence_state Id).

  Local Notation env := (pair_env γ η receivers headers profile).
  Local Notation action := (edit_action fault (pick receivers)).

  Lemma pair_edit_success ys rows info s op xs (Q : postcondition Σ (sequence_state Id) Id) :
    kind s = ListPayload ->
    edit_items (pick receivers) op (pick rows s) = Some xs ->
    operation_typed γ δ objects aux (action op) (env ys rows info) (rec s)
      (call_post (env ys (change_one s xs rows) (edit_effect mode op s info)) Q).
  Proof.
    intros Hfamily Hhit. apply typed_by_update. iIntros (w) "Hx Hw Henv".
    iEval (rewrite (pair_evidence _ _ _ _ _ _ _ _ _ s)) in "Henv".
    iDestruct "Henv" as "([Hpub %Hslot] & Hother & %Hneighbor)".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
    iDestruct (observe_sequence with "Hw Hother") as %[_ Hotherrow].
    have Hlive : ∀ a, live (sequence_heap (storage w)) (rec a).
    { intros a. destruct (decide (a = s)) as [->|Hne].
      - exact (ex_intro _ _ (Hvalid _ _ _ Hrow)).
      - have -> : a = other s by destruct a, s; done.
        exact (ex_intro _ _ (Hvalid _ _ _ Hotherrow)). }
    rewrite Hfamily in Hrow. iEval (rewrite Hfamily) in "Hpub".
    iSplit.
    { iPureIntro. exists (Returned tt), (edit_state w (rec s) (hdr s) xs).
      apply (edit_exact _ _ _ _ _ _ _ _ _ Hrow). by rewrite Hhit. }
    iIntros (out after Hact). apply (edit_exact _ _ _ _ _ _ _ _ _ Hrow) in Hact.
    rewrite Hhit in Hact. destruct Hact as [-> ->].
    iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "(Hs & Hfault & _)".
    iMod (edit_store (pick receivers) γ η (storage w) rs (rec s) (hdr s)
      (pick rows s) op xs Hlive Hhit with "Hs Hpub") as "[Hs Hpub]".
    iModIntro. iFrame "Hx". iSplitL "Hs Hfault".
    - rewrite state_store. iExists rs. by iFrame.
    - rewrite /call_post (pair_evidence _ _ _ _ _ _ _ _ _ s) /row_permission
        /sequence_type /edit_effect /change_one !pick_focus !pick_other Hfamily. by iFrame.
  Qed.

  Lemma edit_rejected ys rows info s op (Q : postcondition Σ (sequence_state Id) Id) :
    kind s = ListPayload ->
    edit_items (pick receivers) op (pick rows s) = None ->
    (∀ w, evidence (env ys rows info) w -∗ Q w (Raised fault)) ->
    operation_typed γ δ objects aux (action op) (env ys rows info) (rec s)
      (call_post (unreachable (env ys rows info)) Q).
  Proof.
    intros Hfamily Hmiss Herror. apply typed_by_update. iIntros (w) "Hx Hw Henv".
    iAssert (⌜payloads (storage w) !! rec s = Some (hdr s,Published (kind s) (pick rows s))⌝)%I
      as %Hrow.
    { iEval (rewrite (pair_evidence _ _ _ _ _ _ _ _ _ s)) in "Henv".
      iDestruct "Henv" as "[[Hpub _] _]".
      iDestruct (observe_sequence with "Hw Hpub") as %[_ Hrow]. done. }
    rewrite Hfamily in Hrow. iSplit.
    { iPureIntro. exists (Raised fault), w.
      apply (edit_exact _ _ _ _ _ _ _ _ _ Hrow). by rewrite Hmiss. }
    iIntros (out after Hact). apply (edit_exact _ _ _ _ _ _ _ _ _ Hrow) in Hact.
    rewrite Hmiss in Hact. destruct Hact as [-> ->].
    iMod (raise_fault with "Hw") as "Hw". iModIntro. iFrame "Hx Hw".
    by iApply Herror.
  Qed.

  Lemma pair_edit_failure ys rows info s op r :
    kind s = ListPayload ->
    edit_items (pick receivers) op (pick rows s) = None ->
    exceptional r = true ->
    operation_typed γ δ objects aux (action op) (env ys rows info) (rec s)
      (call_post (unreachable (env ys rows info)) (result r)).
  Proof.
    intros Hfamily Hmiss Herr. apply edit_rejected; [done|done|].
    iIntros (w) "_". iPureIntro. by split.
  Qed.
End Operations.
