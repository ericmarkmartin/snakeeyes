From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer ReturnObject ReturnResources ReturnTyping ReturnCalls FrameAnalysis FrameFacts
  Items Refinement AbstractCalls Unreachable.

Section Passive.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.

  Lemma passive_operation f Γ x Q :
    passive f = true ->
    operation_typed γ δ objects (sequence_extra fault γ η) (hook_action fault f) Γ x
      (call_post Γ Q).
  Proof.
    intros Hpass. apply typed_by_update. iIntros (w) "Hx [Hg Haux] Henv".
    iDestruct "Hg" as (rs) "[Hs He]".
    iDestruct (root_live with "Hs Hx") as %Hlive. iSplit.
    { iPureIntro. exists (Returned tt), w. by destruct f. }
    iIntros (out after Hact).
    have [-> ->] : out = Returned tt ∧ after = w.
    { destruct f; try discriminate; simpl in Hact; tauto. }
    iModIntro. iFrame "Hx Henv". rewrite /graph_runtime. iFrame "Haux". iExists rs. by iFrame.
  Qed.
End Passive.

Section Objects.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable methods : length_slot -> runtime_action (sequence_state Id) Id (length_value limit).
  Local Notation model := (runtime_layer (sequence_model limit fault) (hook_action fault) methods).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation post := (tracked_result fault x γ η).
  Variable zs : list Z.
  Local Notation check Γ body r := (object_typed model γ δ objects aux Γ zs body (post r)).
  Local Notation row items info := (initial γ η x header family items (known_slot info)).
  Local Notation context ys items info := (receiver_env ys (row items info)).
  Implicit Types (Γ : environment Σ (sequence_state Id) Id) (y : Id)
    (info : facts) (r : object_report) (ys items : list Id).

  Lemma add_object_error b Γ body r :
    check Γ body r -> check Γ body (add_failure b r).
  Proof.
    intros Htyped. eapply typed_post; first exact Htyped.
    iIntros (w out) "H". iDestruct "H" as (result Hdecode) "HP".
    iExists result. iSplit; first done. by iApply tracked_allow_failure.
  Qed.

  Lemma publish_local ys items info i y b :
    names (context ys items info) !! i = Some y ->
    (b = true -> y = x) -> predicts_count items (stored_count info) ->
    check (context ys items info) (ReturnObject i) (returns_local b family info).
  Proof.
    intros Hi Hy Hcount. apply type_return_object with (x := y); first done.
    intros w. rewrite receiver_evidence /evidence /initial big_sepL_singleton.
    destruct b; last by iIntros "_".
    rewrite (Hy eq_refl). iIntros "H". iSplit; first done. iExists header, items. by iFrame.
  Qed.

  Lemma abstract_read ys items info i n next r :
    names (context ys items info) !! i = Some x ->
    (at_index items n = None -> may_error r = true) ->
    (∀ y, at_index items n = Some y -> check (context (y::ys) items info) next r) ->
    check (context ys items info) (BindItem i n next) r.
  Proof.
    intros Hi Hmiss Hnext. eapply return_item with (x := x)
      (D := λ y, context (y::ys) items info) (P := λ y, at_index items n = Some y);
      [done| |done|exact Hnext].
    intros token. eapply operation_evidence.
    - apply (item_operation limit fault γ η token x header family items (known_slot info) n
        (on_raise (post r))). intros Hempty w. iIntros "_". iPureIntro. by split; first apply Hmiss.
    - intros w. by rewrite receiver_evidence.
    - intros w [y|e]; last done.
      rewrite /object_post receiver_evidence loaded_evidence /evidence /initial big_sepL_singleton.
      done.
  Qed.

  Lemma abstract_invoke ys items info f i next r :
    names (context ys items info) !! i = Some x ->
    allowed family f = true ->
    check (context ys (next_items f x items) (update_facts mode f info)) next r ->
    check (context ys items info) (Call (Invoke f) i next) (add_failure (may_raise f) r).
  Proof.
    intros Hi Hallow Hnext. eapply return_call with (x := x)
      (Δ := context ys (next_items f x items) (update_facts mode f info)).
    - done.
    - by rewrite !receiver_names.
    - intros token. eapply operation_evidence.
      + exact (call_abstract limit fault γ η token x header mode f 0 family items info
          (Report None (may_error r)) Hallow).
      + intros w. by rewrite receiver_evidence.
      + intros w [[]|e]; last done. by rewrite /call_post receiver_evidence.
    - by apply add_object_error.
  Qed.

  Lemma object_abort Γ i y next :
    names Γ !! i = Some y -> check_scope (length (names Γ)) (length zs) next = true ->
    check Γ (Call (Invoke AbortCall) i next) returns_error.
  Proof.
    intros Hi Hscope. eapply return_call with (x := y) (Δ := unreachable Γ);
      [done|apply same_unreachable_names| |].
    - intros token. apply typed_by_update. iIntros (w) "Hy Hw _". iSplit.
      { iPureIntro. by exists (Raised fault), w. }
      iIntros (out after [_Hout _Hafter]). subst out after.
      iMod (raise_fault with "Hw") as "Hw". by iFrame.
    - eapply type_impossible; [done| |by rewrite channel_names same_unreachable_names].
      destruct Γ as [|[z R] rest].
      + rewrite /names /= lookup_nil in Hi. discriminate.
      + by iIntros (w) "[[_ []] _]".
  Qed.
End Objects.
