From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer AbstractCalls Identity IdentityFacts PairAnalysis PairFacts FrameFacts
  FrameAnalysis ObjectAnalysis Items ActionUpdate Refinement.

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

  Definition row_permission rows info s w :=
    sequence_type γ η (hdr s) (kind s) (pick rows s) (known_slot (pick info s)) w (rec s).

  Definition pair_env ys rows info : environment Σ (sequence_state Id) Id :=
    receiver_env ys [(receivers.1,λ w _, (row_permission rows info First w ∗
      row_permission rows info Second w)%I); (receivers.2,unknown)].

  Lemma pair_names ys rows info :
    names (pair_env ys rows info) = ys ++ [receivers.1;receivers.2].
  Proof. by rewrite /pair_env receiver_names. Qed.

  Lemma pair_evidence ys rows info w s :
    evidence (pair_env ys rows info) w ⊣⊢
      row_permission rows info s w ∗ row_permission rows info (other s) w.
  Proof.
    rewrite /pair_env receiver_evidence /evidence !big_sepL_cons big_sepL_nil /= !right_id.
    destruct s; first done. iSplit; by iIntros "[$ $]".
  Qed.

  Lemma pair_action ys rows info s f :
    classes -> allowed (kind s) f = true ->
    operation_typed γ δ objects aux (hook_action fault f) (pair_env ys rows info) (rec s)
      (try_post (pair_env ys (rows_step receivers f s rows) (pair_effect mode profile f s info))
        (λ e, pair_env (e::ys) rows info) (negb (always_aborts f) = true)
        (λ e, e = fault ∧ may_raise f = true)).
  Proof.
    intros Hclasses Hallow. apply typed_by_update. iIntros (w) "Hx Hw Henv".
    iEval (rewrite (pair_evidence _ _ _ _ s)) in "Henv".
    iDestruct "Henv" as "([Hpub %Hslot] & Hother & %Hneighbor)".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
    iSplit. { iPureIntro. by eapply call_progress. }
    iIntros (out after Hstep).
    have Hchange := call_change fault _ _ _ _ w Hvalid Hrow mode f _ out after Hslot Hstep.
    destruct out as [[]|e].
    - destruct Hchange as [Hchange Hafter].
      have Hnormal : negb (always_aborts f) = true.
      { destruct f; try done. by destruct Hstep as [Hbad _]. }
      have Hsecond := neighboring_slot fault _ w after _ _ _ _ mode f _
        (pick info (other s)) Hvalid Hrow (classes_side _ _ s Hclasses) Hneighbor Hstep.
      iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "(Hs & Hfault & _)".
      iMod (update_payload limit fault γ η _ _ _ _ _ _ _ _ Hchange
        with "Hx Hs Hpub") as "(Hx & Hs & Hpub)".
      iModIntro. iFrame "Hx". iSplitL "Hs Hfault".
      + rewrite state_store. iExists rs. by iFrame.
      + rewrite /try_post (pair_evidence _ _ _ _ s) /row_permission /sequence_type
          /rows_step /pair_effect /change_one !pick_focus !pick_other. by iFrame.
    - destruct Hchange as [Hraise [-> ->]]. iMod (raise_fault with "Hw") as "Hw".
      iModIntro. iFrame "Hx Hw". rewrite /try_post /pair_env !receiver_evidence.
      rewrite /evidence !big_sepL_cons big_sepL_nil /row_permission /sequence_type.
      destruct s; by iFrame.
  Qed.

  Lemma pair_call ys rows info s f r :
    classes -> allowed (kind s) f = true ->
    operation_typed γ δ objects aux (hook_action fault f) (pair_env ys rows info) (rec s)
      (call_post (pair_env ys (rows_step receivers f s rows) (pair_effect mode profile f s info))
        (result (add_error (may_raise f) r))).
  Proof.
    intros Hclass Hallow.
    eapply operation_evidence; [exact (pair_action ys rows info s f Hclass Hallow)|done|].
    intros w [[]|e]; first by iIntros "[_ $]".
    iIntros "[%He _]". iPureIntro. destruct He as [-> Hraise]. simpl. by rewrite Hraise.
  Qed.

  (* The existing read promotes a structural borrow to a root. The
     second row's ownership and slot evidence frame across the read
     because this operation leaves the whole machine world unchanged. *)
  Lemma pair_read ys rows info s n r :
    (at_index (pick rows s) n = None -> exceptional r = true) ->
    operation_typed γ δ objects aux (item_action fault n) (pair_env ys rows info) (rec s)
      (object_post γ (λ y, pair_env (y::ys) rows info)
        (λ y, at_index (pick rows s) n = Some y) (result r)).
  Proof.
    intros Herror.
    have Hmiss : at_index (pick rows s) n = None -> ∀ w,
      evidence (initial (Σ := Σ) γ η (rec s) (hdr s) (kind s) (pick rows s)
        (known_slot (pick info s))) w -∗ result r w (Raised fault).
    { intros Hnone w. iIntros "_". iPureIntro. split; [by apply Herror|done]. }
    have Hupdate := proj1 (operation_update (ghost_varG0 := ghost_varG0) γ objects aux (item_action fault n) _ _ _)
      (λ token, item_operation limit fault γ η token (rec s) (hdr s) (kind s)
        (pick rows s) (known_slot (pick info s)) n (result r) Hmiss).
    apply typed_by_update. iIntros (w) "Hx Hw Henv".
    iEval (rewrite (pair_evidence _ _ _ _ s)) in "Henv".
    iDestruct "Henv" as "[Hrow Hother]".
    iDestruct (Hupdate w with "Hx Hw [Hrow]") as "[$ Hstep]".
    { by rewrite /evidence /initial big_sepL_singleton. }
    iIntros (out after Hact). iMod ("Hstep" $! out after with "[]") as "(Hx & Hw & Hpost)";
      first done.
    destruct Hact as (h & k & xs & _ & _ & ->). iModIntro. iFrame "Hx Hw".
    destruct out as [y|e]; last done.
    iDestruct "Hpost" as "($ & $ & Hrow)".
    rewrite (pair_evidence _ _ _ _ s). iFrame "Hother". by rewrite loaded_evidence.
  Qed.

  Lemma pair_guard ys rows info s y :
    operation_typed γ δ objects aux (guard_action fault receivers s) (pair_env ys rows info) y
      (try_post (pair_env ys rows info) (λ e, pair_env (e::ys) rows info)
        (y = rec s) (λ e, e = fault ∧ y ≠ rec s)).
  Proof.
    apply typed_by_update. iIntros (w) "Hy Hw Henv".
    iSplit.
    { iPureIntro. destruct (decide (y = rec s)).
      - exists (Returned tt), w. split; last left; done.
      - exists (Raised fault), w. split; last right; done. }
    iIntros (out after [-> [[Heq ->]|[Hne ->]]]).
    - iModIntro. rewrite /try_post. by iFrame.
    - iMod (raise_fault with "Hw") as "Hw". iModIntro. iFrame "Hy Hw".
      rewrite /try_post /pair_env !receiver_evidence. by iFrame.
  Qed.
End Operations.
