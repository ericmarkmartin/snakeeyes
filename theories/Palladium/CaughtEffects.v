From Stdlib Require Import Bool ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer AbstractCalls Identity IdentityFacts PairAnalysis PairFacts FrameFacts
  FrameAnalysis ObjectAnalysis Items ActionUpdate ListEdits PairOperations PairEdits
  Refinement InferSound Unreachable CaughtFacts.

Section Calls.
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
  Variable methods : length_slot -> runtime_action (sequence_state Id) Id (length_value limit).
  Local Notation active := (runtime_layer model (invoke_callback model) methods).
  Local Notation check Γ zs body r := (typed_regs active γ δ objects aux Γ zs body (result r)).
  Implicit Types (zs : list Z) (Δ : environment Σ (sequence_state Id) Id).

  (* These callbacks accept any live receiver. Only the indicator can
     change and the error is always the reserved object. *)
  Lemma independent_action ys rows info f y :
    independent_hook f = true ->
    operation_typed γ δ objects aux (hook_action fault f) (env ys rows info) y
      (try_post (env ys rows info) (λ e, env (e::ys) rows info) (negb (always_aborts f) = true)
        (λ e, e = fault ∧ may_raise f = true)).
  Proof.
    intros Hind. apply typed_by_update. iIntros (w) "Hy Hw Henv".
    iAssert (⌜live (objects w) y⌝)%I as %Hlive.
    { iDestruct "Hw" as "[Hg _]". iDestruct "Hg" as (rs) "[Hs _]".
      by iApply (root_live with "Hs Hy"). }
    iSplit.
    { iPureIntro. destruct f; try discriminate.
      - by exists (Returned tt), w.
      - by exists (Raised fault), w.
      - by exists (Returned tt), w.
      - exists (Returned tt), w. split; [by left|done]. }
    iIntros (out after Hstep).
    have Hcases : after = w ∧
        ((out = Returned tt ∧ negb (always_aborts f) = true) ∨
         (out = Raised fault ∧ may_raise f = true)).
    { destruct f; try discriminate; simpl in *; intuition congruence. }
    destruct Hcases as [-> [[-> Hnormal]|[-> Herror]]].
    - iModIntro. by iFrame.
    - iMod (raise_fault with "Hw") as "Hw". iModIntro. iFrame "Hy Hw".
      rewrite /try_post /pair_env !receiver_evidence. by iFrame.
  Qed.

  Lemma inferred_hook ys rows info zs i y f yes no Δ a b r :
    names (env ys rows info) !! i = Some y -> names Δ = names (env ys rows info) ->
    operation_typed γ δ objects aux (hook_action fault f) (env ys rows info) y
      (try_post Δ (λ e, env (e::ys) rows info) (negb (always_aborts f) = true)
        (λ e, e = fault ∧ may_raise f = true)) ->
    (∀ p, a = Some p -> check Δ zs yes p) ->
    (∀ p, b = Some p -> check (env (fault::ys) rows info) zs no p) ->
    hook_paths f a b = Some r ->
    check (env ys rows info) zs (TryCall (ApplyHook f) i yes no) r.
  Proof.
    intros Hi Hnames Hcall Hyes Hno Hjoin.
    destruct (path_coverage _ _ _ _ _ Hjoin) as [Hnormal Herror].
    eapply TyTryCall with (x := y) (Δ := Δ) (D := λ e, env (e::ys) rows info)
      (N := negb (always_aborts f) = true) (P := λ e, e = fault ∧ may_raise f = true);
      [done|done|done|done|done| |].
    - intros Hsuccess. destruct (Hnormal Hsuccess) as (t & Ht & Hle).
      by eapply weaken_inferred; [exact Hle|apply Hyes].
    - intros e [-> Hfailure]. destruct (Herror Hfailure) as (t & Ht & Hle).
      by eapply weaken_inferred; [exact Hle|apply Hno].
  Qed.

  Local Notation update op rows s := (edit_items (pick receivers) op (pick rows s)).
  Local Notation changed ys rows info op s xs :=
    (env ys (change_one s xs rows) (edit_effect mode op s info)).

  Lemma catch_success ys rows info s op xs :
    kind s = ListPayload ->
    update op rows s = Some xs ->
    operation_typed γ δ objects aux (edit_action fault (pick receivers) op) (env ys rows info) (rec s)
      (try_post (changed ys rows info op s xs) (λ e, env (e::ys) rows info) True (λ _, False)).
  Proof.
    intros Hkind Hedit.
    eapply operation_evidence; [exact (pair_edit_success mode fault γ η δ receivers headers profile
      ys rows info s op xs (λ _ _, False%I) Hkind Hedit)|done|].
    intros w [[]|e]; [by iIntros "$"|by iIntros "[]"].
  Qed.

  Lemma catch_failure ys rows info s op :
    kind s = ListPayload ->
    update op rows s = None ->
    operation_typed γ δ objects aux (edit_action fault (pick receivers) op) (env ys rows info) (rec s)
      (try_post (env ys rows info) (λ e, env (e::ys) rows info) False (λ e, e = fault)).
  Proof.
    intros Hkind Hedit.
    have Hact := edit_rejected fault γ η δ receivers headers profile ys rows info s op
      (λ w out, (⌜out = Raised fault⌝ ∗ evidence (env ys rows info) w)%I) Hkind Hedit.
    eapply operation_evidence; [apply Hact|done|].
    - iIntros (w) "Henv". by iFrame.
    - intros w [[]|e].
      + destruct ys; by iIntros "[[] _]".
      + iIntros "[%He Hev]". injection He as ->.
        rewrite /try_post /pair_env !receiver_evidence. by iFrame.
  Qed.

  Lemma inferred_edit ys rows info zs i s op yes no a b r :
    names (env ys rows info) !! i = Some (rec s) ->
    kind s = ListPayload -> predicts_count (pick rows s) (stored_count (pick info s)) ->
    (∀ xs p, update op rows s = Some xs -> a = Some p ->
      check (changed ys rows info op s xs) zs yes p) ->
    (∀ p, b = Some p -> check (env (fault::ys) rows info) zs no p) ->
    edit_paths op (pick info s) a b = Some r ->
    check (env ys rows info) zs (TryCall (EditList op) i yes no) r.
  Proof.
    intros Hi Hkind Hcount Hyes Hno Hjoin.
    have Hpath := edit_paths_covered receivers _ _ _ _ _ _ Hcount Hjoin.
    destruct (update op rows s) as [xs|] eqn:Hedit; destruct Hpath as (p & Hp & Hle).
    - eapply TyTryCall with (x := rec s) (Δ := changed ys rows info op s xs)
        (D := λ e, env (e::ys) rows info) (N := True) (P := λ _, False);
        [done|by rewrite !pair_names|done|by apply catch_success|done| |done].
      intros _. eapply weaken_inferred; [exact Hle|by apply Hyes].
    - eapply TyTryCall with (x := rec s) (Δ := env ys rows info)
        (D := λ e, env (e::ys) rows info) (N := False) (P := λ e, e = fault);
        [done|done|done|by apply catch_failure|done|done|].
      intros e ->. eapply weaken_inferred; [exact Hle|by apply Hno].
  Qed.
End Calls.
