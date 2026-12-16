From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Resources Refinement Sequences Length
  Analysis AbstractCalls FrameFacts ReturnObject ReturnCalls DecisionTyping DecisionAnalysis
  DecisionObject TruthSequence TruthPredict TruthType Select SelectType SelectReport.

Section Post.
  Context `{Countable Id}.
  Variable fault x : Id.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Implicit Types (r : selection Id) (out : api_result Id Id) (w : sequence_state Id).

  Definition selection_result r w out :=
    match out with
    | Returned v => ∃ info items,
        (v,info) ∈ candidate_results r ∧ predicts_count items (stored_count info) ∧
        payloads (storage w) !! x = Some (hd,Published family items) ∧
        slot_evidence w (sequence_class hd) (known_slot info)
    | Raised e => test_failure r = true ∧ e = fault
    end.

  Lemma inferred_identity r w v out :
    always_returns r v = true -> selection_result r w out -> out = Returned v.
  Proof.
    intros Hv. destruct out as [z|e].
    - intros (info & items & Hpath & _). by rewrite (identity_inferred r v z info Hv Hpath).
    - intros [Hfailed _]. by rewrite /always_returns Hfailed in Hv.
  Qed.

  Lemma inferred_count r w v n :
    count_on_return r v n = true -> selection_result r w (Returned v) ->
    ∃ items, payloads (storage w) !! x = Some (hd,Published family items) ∧ length items = n.
  Proof.
    intros Hcheck (info & items & Hpath & Hcount & Hrow & Hslot).
    rewrite (count_inferred _ _ _ _ Hcheck Hpath) in Hcount. by exists items.
  Qed.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation core := (graph_runtime objects γ id (sequence_extra fault γ η)).

  (* Keep the unique permission for the original receiver separately
     from whichever root the caller acquires as its result. *)
  Definition selection_post r w out : iProp Σ :=
    match out with
    | Returned v => (∃ info items,
        ⌜(v,info) ∈ candidate_results r ∧ predicts_count items (stored_count info)⌝ ∗
        sequence_type γ η hd family items (known_slot info) w x)%I
    | Raised e => ⌜test_failure r = true ∧ e = fault⌝%I
    end.

  Lemma selection_observe r w out :
    core w (pending_error out) -∗ selection_post r w out -∗ ⌜selection_result r w out⌝.
  Proof.
    destruct out as [v|e]; last by iIntros "_ $".
    iIntros "Hw H". iDestruct "H" as (info items [Hpath Hcount]) "[Hpub %Hslot]".
    iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "[Hs _]".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow. iPureIntro. by exists info, items.
  Qed.
End Post.

Section Checker.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable methods : gmap Id boolean_method.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x y : Id.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Local Notation m := (sequence_model limit fault).
  Local Notation ask := (question limit fault methods).
  Local Notation effective := (methods !! sequence_class hd).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation ctx := (alias_context γ η x hd 0 family).
  Local Notation post := (selection_post fault x hd family γ η).

  (* Testing the left operand requires no facts about the other
     local. Its independent root lasts throughout the callback. *)
  Theorem infer_selection_typed how items info r zs :
    predicts_count items (stored_count info) ->
    infer_selection mode limit family effective how x y info = Some r ->
    object_decision_typed m ask γ δ objects aux (receiver_env [y] (ctx items info))
      zs (short_circuit how tt) (post r).
  Proof.
    intros Hcount. rewrite /infer_selection.
    destruct (predict_truth _ _ _ _ _ _ _) as [p|] eqn:Hp; last discriminate. intros [= <-].
    destruct (truth_inspection mode limit fault methods γ η x hd family 0 0 info p
      (ctx items info) (Nat.lt_0_succ _) (ex_intro _ items (conj Hcount eq_refl)) Hp)
      as (tested & D & Hi & Hask & Hnext).
    change (Some x = Some tested) in Hi. injection Hi as <-.
    apply (short_circuit_typed m ask γ δ objects aux _
      (λ b, receiver_env [y] (D b)) (possible p) zs how tt x y); first done.
    - intros token. eapply operation_evidence; first exact (Hask token).
      + intros w. by rewrite receiver_evidence.
      + intros w [b|e]; last done. by rewrite /decision_post receiver_evidence.
    - intros b (changed & Hb). have [Hnames _] := Hnext b changed Hb.
      by rewrite !receiver_names Hnames.
    - intros b (changed & Hb) w.
      destruct (Hnext b changed Hb) as [_ (ys & Hys & Henv)].
      rewrite receiver_evidence Henv alias_permission.
      iIntros "H". iExists changed, ys. iFrame "H". iPureIntro. split; last done.
      apply candidate_exact. by exists b.
  Qed.
End Checker.
