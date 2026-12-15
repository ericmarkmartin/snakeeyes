From Stdlib Require Import Bool ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Refinement SlotProgram MethodEffect MethodRules Analysis Infer AbstractCalls InferSound
  MethodInfer DynamicMethods DispatchPaths Safety Named Initialization Identity IdentityFacts
  PairAnalysis PairFacts CellAliases CellFacts CellEdits PairOperations PairSound PairBootstrap
  PairMethods.

Section Methods.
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
  Variable implementations : length_slot -> option (hook * Z).
  Local Notation base := (paired_model limit fault receivers).
  Local Notation handlers := (lift_methods implementations).
  Local Notation active := (effectful_methods base fault handlers).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation core := (graph_runtime objects γ id aux).
  Local Notation env := (pair_env γ η receivers headers profile).
  Local Notation ids ys := (ys ++ [receivers.1;receivers.2]).
  Local Notation post r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).
  Local Notation step_post next r := (bind_post active (λ _, next) (covers r) (post r)).
  Local Notation op := (operation_typed γ δ objects aux (size_action active)).
  Local Notation check Γ zs body r := (typed_regs active γ δ objects aux Γ zs body (post r)).
  Local Notation rec s := (pick receivers s).
  Local Notation kind s := (pick (families profile) s).
  Local Notation selected s := (λ w : sequence_state Id, slots w !! sequence_class (pick headers s)).
  Local Notation assume_slot := (refine_slots profile).
  Local Notation read := (paired_measurement mode limit profile implementations).
  Implicit Types (ys : list Id) (rows : duo (list Id)) (info : duo facts) (s : side)
    (w : sequence_state Id) (k : length_slot) (Γ : environment Σ (sequence_state Id) Id).
  Hypothesis classes : classes_match headers profile.
  Hypothesis distinct : separate receivers.

  Lemma refine_counts rows s k info :
    counts_match rows info -> counts_match rows (assume_slot s k info).
  Proof.
    intros Hcounts who. destruct s, who, (shared_class profile) eqn:Hshared;
      rewrite /refine_slots Hshared; apply Hcounts.
  Qed.

  Lemma select_class ys rows info s k w :
    selected s w = Some k ->
    evidence (env ys rows info) w -∗ evidence (env ys rows (assume_slot s k info)) w.
  Proof.
    intros Hslot. rewrite !(pair_evidence _ _ _ _ _ _ _ _ _ s)
      /row_permission /sequence_type /refine_slots pick_focus pick_other.
    iIntros "([Hrow _] & Hother & %Hknown)".
    destruct (shared_class profile) eqn:Hshare; iFrame.
    - apply (classes_side headers profile s classes) in Hshare.
      by rewrite /slot_evidence /with_slot /= -Hshare.
    - done.
  Qed.

  Lemma effective_class ys rows info s w :
    core w None -∗ evidence (env ys rows info) w -∗
    ⌜effective_slot w (rec s) = selected s w ∧
      slot_evidence w (sequence_class (pick headers s)) (known_slot (pick info s))⌝.
  Proof.
    rewrite (pair_evidence _ _ _ _ _ _ _ _ _ s).
    iIntros "Hw [[Hpub %Hslot] _]".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
    destruct (class_from_payload _ _ _ _ _ Hvalid Hrow) as (d & Hd & Hclass).
    iPureIntro. by rewrite /effective_slot Hd Hclass.
  Qed.

  Lemma paired_body ys rows info s k f z :
    known_slot (pick info s) = Some k -> implementations k = Some (f,z) ->
    allowed (kind s) f = true ->
    op (env ys rows info) (rec s)
      (step_post (env ys (rows_step receivers f s rows) (pair_effect mode profile f s info))
        (method_report limit f z)).
  Proof.
    intros Hknown Hentry Hallow.
    eapply (method_operation base fault handlers γ objects aux (raise_fault _ _ _)
      _ (rec s) _ k (ApplyHook f) z).
    - iIntros (w) "Hw Henv".
      iDestruct (effective_class _ _ _ s _ with "Hw Henv") as %[Hkey Hslot].
      rewrite Hknown in Hslot. iPureIntro. change (effective_slot w (rec s) = Some k). by rewrite Hkey.
    - by rewrite /lift_methods Hentry.
    - intros token. eapply operation_evidence.
      + exact (pair_action mode limit fault γ η token receivers headers profile
          ys rows info s f classes Hallow).
      + done.
      + intros after [[]|e].
        * iIntros "[%Hnormal Henv]". apply negb_true_iff in Hnormal.
          rewrite /method_report Hnormal /method_result /raw_method_result.
          have Hresult := included_result fault _ _ _ (added_error (may_raise f) _)
            (scalar_report_sound limit fault z).
          change (maximum base) with limit.
          destruct (convert_scalar limit fault (Returned z)); by iFrame.
        * iIntros "[%He _]". destruct He as [-> Hraise].
          rewrite /method_report. destruct (always_aborts f); first done.
          iPureIntro. split; last done. simpl. by rewrite Hraise.
  Qed.


  Lemma paired_primitive ys rows info s Γ :
    counts_match rows info ->
    (∀ w, evidence Γ w -∗
      ⌜slot_cases (selected s) implementations [] w⌝ ∗ evidence (env ys rows info) w) ->
    op Γ (rec s) (step_post (env ys rows info) (measure limit (pick info s))).
  Proof.
    intros Hcounts Hfallback. eapply (fallback_operation base fault handlers).
    - iIntros (w) "Hw Henv". iDestruct (Hfallback with "Henv") as "[%Hcases Henv]".
      iDestruct (effective_class _ _ _ s _ with "Hw Henv") as %[Hkey _].
      iPureIntro. intros k Hk. change (effective_slot w (rec s) = Some k) in Hk.
      rewrite Hkey in Hk. by rewrite /lift_methods (Hcases k Hk (not_elem_of_nil k)).
    - intros token. eapply typed_by_contract with
        (P := λ w, admits fault (measure limit (pick info s))
          (length_result (inspect_length limit fault w (rec s)))); first apply length_contract.
      + iIntros (w) "Hw Henv". iDestruct (Hfallback with "Henv") as "[_ Henv]".
        iEval (rewrite (pair_evidence _ _ _ _ _ _ _ _ _ s)) in "Henv".
        iDestruct "Henv" as "[[Hpub %Hslot] _]".
        iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
        iPureIntro. exact (measurement_sound limit fault w _ _ _ _ (pick info s)
          Hvalid Hrow (Hcounts s) Hslot).
      + iIntros (w out after Hresult Hstep) "Henv".
        apply size_exact in Hstep as [-> ->]. iDestruct (Hfallback with "Henv") as "[_ Henv]".
        destruct (inspect_length limit fault w (rec s)); by iFrame.
  Qed.

  Lemma known_pair_path ys rows info mem s k zs body visit r :
    counts_match rows info -> memory_valid (ids ys) rows mem ->
    known_slot (pick info s) = Some k ->
    read s k info mem visit = Some r ->
    (∀ Γ rows' changed saved measured reply,
      names Γ = ids ys ->
      counts_match rows' changed ->
      memory_valid (ids ys) rows' saved ->
      op Γ (rec s) (step_post (env ys rows' changed) measured) ->
      visit changed saved measured = Some reply ->
      check Γ zs body reply) ->
    check (env ys rows info) zs body r.
  Proof.
    intros Hcounts Hmem Hknown Hread Hvisit. unfold paired_measurement in Hread.
    destruct (implementations k) as [[f z]|] eqn:Hentry.
    - destruct (allowed _ _) eqn:Hallow; last discriminate.
      eapply (Hvisit _ (rows_step receivers f s rows) _ _ _ r);
        [apply pair_names|by apply pair_counts| |by eapply paired_body|exact Hread].
      apply memory_after_hook; [done|apply Hcounts].
    - eapply (Hvisit _ rows info mem _ r); [apply pair_names|done|done| |exact Hread].
      apply paired_primitive; first done. intros w. rewrite (pair_evidence _ _ _ _ _ _ _ _ _ s).
      iIntros "([Hpub %Hslot] & Hother)". iSplit; last by iFrame. iPureIntro.
      rewrite Hknown in Hslot.
      intros key Hkey _. change (selected s w = Some k) in Hslot.
      rewrite Hslot in Hkey. by injection Hkey as <-.
  Qed.

  Theorem paired_dispatch_correct keys :
    covers_table keys implementations ->
    pair_reader_correct limit fault γ η δ receivers headers profile (invoke_length active)
      (paired_dispatch mode limit profile implementations keys).
  Proof.
    intros Hcomplete ys rows info mem hs i y zs body visit r Hvalid Hcounts Hmem Hy Hread Hvisit.
    unfold paired_dispatch in Hread. destruct (receiver_at hs i) as [s|] eqn:Hs; last discriminate.
    have Hreceiver := select_receiver _ distinct _ _ _ _ Hvalid Hs.
    rewrite Hreceiver in Hy. injection Hy as <-.
    destruct (known_slot (pick info s)) as [k|] eqn:Hknown.
    { exact (known_pair_path _ _ _ _ s k zs body visit r Hcounts Hmem Hknown Hread Hvisit). }
    have Hnonempty : env ys rows info ≠ [] by destruct ys.
    refine (dispatch_sound active fault γ δ objects aux _ zs body (selected s) implementations
      (λ key, env ys rows (assume_slot s key info))
      (λ key, read s key (assume_slot s key info) mem visit)
      (visit info mem (measure limit (pick info s))) Hnonempty _ _ keys r Hcomplete _ _ Hread).
    - intros. by rewrite !pair_names.
    - intros k w. apply select_class.
    - intros key a Ha.
      eapply (known_pair_path ys rows (assume_slot s key info) mem s key zs body visit a);
        [by apply refine_counts|done|by rewrite /refine_slots pick_focus|exact Ha|exact Hvisit].
    - intros a Ha. eapply Hvisit; [by rewrite guarded_names pair_names|exact Hcounts|done| |exact Ha].
      apply paired_primitive; first done. intros w. rewrite guarded_evidence //. by iIntros "$".
  Qed.
End Methods.

Section Adequacy.
  Context `{Countable Id, EqDecision Name}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable h : object_heap Id.
  Variable receivers : duo Id.
  Variable headers : duo (sequence_header Id).
  Variable kinds : duo array_kind.
  Variable rows : duo (list Id).
  Variable a b : Name.
  Local Notation base := (paired_model limit fault receivers).
  Local Notation profile := (profile_of headers kinds).
  Local Notation start := (pair_start h receivers headers kinds rows).
  Local Notation info := (starting_pair rows).
  Local Notation model table := (effectful_methods base fault (lift_methods (table_lookup table))).

  Hypothesis distinct : separate receivers.
  Hypothesis closed : heap_closed h.
  Hypothesis first_row :
    object_at h receivers.1 (sequence_record headers.1 (Published kinds.1 rows.1)).
  Hypothesis second_row :
    object_at h receivers.2 (sequence_record headers.2 (Published kinds.2 rows.2)).
  Hypothesis reserved : live h fault.

  Theorem pair_table_sound table body r (φ : outcome Id -> Prop) :
    inspect_pair_table mode limit profile table a b info body = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := named_machine (model table)) NotStuck
      (NamedFrame [(a,receivers.1);(b,receivers.2)] [] body) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    apply (pair_reader_sound mode limit fault h receivers headers kinds rows a b
      distinct closed first_row second_row reserved (invoke_length (model table))
      (table_reader mode limit profile table)).
    intros γ η δ. destruct table as [|entry rest].
    - by apply ordinary_reader_correct.
    - apply paired_dispatch_correct; [apply pair_classes|done|apply table_complete].
  Qed.
End Adequacy.
