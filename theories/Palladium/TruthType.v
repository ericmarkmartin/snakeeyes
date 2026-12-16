From Stdlib Require Import Bool ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage Truth.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Resources Typing Refinement Sequences Length
  Analysis Infer AbstractCalls InferSound Decision DecisionTyping DecisionAnalysis DecisionProof
  QueryTransfer TruthTest TruthSequence TruthPredict TruthFallback.

Section Typing.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable methods : gmap Id boolean_method.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x : Id.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Variable d : nat.
  Local Notation model := (sequence_model limit fault).
  Local Notation query := (question limit fault methods).
  Local Notation effective := (methods !! sequence_class hd).
  Local Notation context items info := (alias_context γ η x hd d family items info).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation core := (graph_runtime objects γ id aux).
  Local Notation results r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).
  Local Notation effects D p := (decision_post D (possible p) (results (fails p))).

  Lemma observe_route items info w :
    core w None -∗ evidence (context items info) w -∗ ⌜bool_lookup methods w x = effective⌝.
  Proof.
    iIntros "Hw Henv". iEval (rewrite alias_permission) in "Henv".
    iDestruct "Henv" as "[Hpub _]".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow]. iPureIntro.
    exact (proj1 (sequence_route methods w x hd family items Hvalid Hrow)).
  Qed.

  Lemma absent_operation items info :
    effective = None -> predicts_count items (stored_count info) ->
    ∀ token, operation_typed γ token objects aux (query tt) (context items info) x
      (effects (length_env γ η x hd family d items info) (length_prediction limit info)).
  Proof.
    intros Hnone Hcount.
    eapply (transfer_query γ objects aux (question limit fault ∅ tt) (query tt)
      _ _ _ _ id (λ w, bool_lookup methods w x = None));
      last by intros token; apply fallback_operation.
    - rewrite -Hnone. apply observe_route.
    - intros w out after Hr. rewrite (fallback_selected _ _ _ _ _ _ _ Hr).
      split.
      + intros Hvalid. exists out. split; last done.
        by apply (fallback_selected _ _ _ _ _ _ _ (no_boolean w x)).
      + intros (r & Hstep & ->). by apply (fallback_selected _ _ _ _ _ _ _ (no_boolean w x)).
    - done.
    - by iIntros (w r) "$".
  Qed.

  Definition method_env items info m (_ : bool) :=
    context (next_items (behavior m) x items) (update_facts mode (behavior m) info).

  Lemma method_operation items info method :
    effective = Some method -> allowed family (behavior method) = true ->
    ∀ token, operation_typed γ token objects aux (query tt) (context items info) x
      (effects (method_env items info method) (method_prediction mode method info)).
  Proof.
    intros Hmethod Hallowed.
    eapply (transfer_query_update γ objects aux (hook_action fault (behavior method)) (query tt)
      _ _ _ _ (finish_boolean fault (answer method)) (λ w, bool_lookup methods w x = Some method));
      last by intros token; apply (try_abstract limit fault γ η token x hd mode).
    - rewrite -Hmethod. apply observe_route.
    - intros w out after Hr. by apply boolean_selected.
    - iIntros (w [[]|e]) "Hw HK".
      + iDestruct "HK" as "[%Hsuccess Henv]". apply negb_true_iff in Hsuccess.
        rewrite /finish_boolean /method_prediction Hsuccess. destruct (answer method) as [[|]|].
        * iModIntro. iFrame "Hw Henv". iPureIntro. by eexists.
        * iModIntro. iFrame "Hw Henv". iPureIntro. by eexists.
        * iMod (raise_fault with "Hw") as "Hw". iModIntro. by iFrame.
      + iDestruct "HK" as "[%Hfailure _]". destruct Hfailure as [-> Herror].
        rewrite /finish_boolean /method_prediction Herror.
        iModIntro. iFrame "Hw". by destruct (answer method) as [[|]|].
  Qed.

  Definition describes info Γ :=
    ∃ items, predicts_count items (stored_count info) ∧ Γ = context items info.

  (* The two post-call environments are independent of the machine
     token. This allows a frame with an additional result channel to
     reuse the same inspector by lifting the underlying operation. *)
  Lemma truth_inspection i info p Γ :
    i < S d -> describes info Γ ->
    predict_truth mode limit family effective tt i info = Some p ->
    ∃ y D, names Γ !! i = Some y ∧
      (∀ token, operation_typed γ token objects aux (query tt) Γ y (effects D p)) ∧
      (∀ b changed, chosen p b = Some changed ->
        names (D b) = names Γ ∧ describes changed (D b)).
  Proof.
    intros Hi (items & Hcount & ->).
    rewrite /predict_truth. destruct effective as [method|] eqn:Hmethod.
    - destruct (allowed family (behavior method)) eqn:Hallow; last discriminate.
      intros [= <-]. exists x, (method_env items info method). split; first by apply alias_index.
      split; first by intros token; apply method_operation.
      intros b changed Hb. apply method_changed in Hb as ->. split; first apply alias_identities.
      eexists. split; last reflexivity. by apply update_count.
    - intros [= <-]. exists x, (length_env γ η x hd family d items info).
      split; first by apply alias_index. split; first by intros token; apply absent_operation.
      intros b changed Hb. apply length_changed in Hb as ->. split; first apply alias_identities.
      eexists. split; last reflexivity. by apply length_refined.
  Qed.

  Theorem truth_inspector :
    inspectors_correct query fault γ δ objects aux
      (predict_truth mode limit family effective) describes (S d).
  Proof.
    intros [] i info p Γ Hi Hctx Hinfer.
    destruct (truth_inspection i info p Γ Hi Hctx Hinfer) as (y & D & Hy & Hask & Hpost).
    exists y, D. split; first done. split; [apply Hask|exact Hpost].
  Qed.

  Theorem truth_typed items info rs zs tree r :
    predicts_count items (stored_count info) -> registers rs zs ->
    check_truth mode limit family effective d rs tree info = Some r ->
    decision_typed model query γ δ objects aux (context items info) zs tree (results r).
  Proof.
    intros Hcount Hregs Hinfer. eapply analyze_decision_sound; [apply truth_inspector| | |exact Hinfer].
    - intros body a result Γ Hscope (ys & Hys & ->) Hr. by eapply infer_sound.
    - by exists items.
  Qed.
End Typing.
