From Stdlib Require Import Bool ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences
  Length Scope Analysis Infer Identity PairAnalysis PairFacts ExceptionalJoin Refinement
  Unreachable InferSound.

(* A delegated operation that succeeds can be followed either by a
   return or by a late error. If it fails first, only the early-error
   path is possible. Both possible errors execute the same handler. *)
Lemma after_coverage f yes late early r :
  after_paths f yes late early = Some r ->
  (negb (always_aborts f) = true ->
    ∃ a b, yes = Some a ∧ late = Some b ∧ included a r ∧ included b r) ∧
  (may_raise f = true -> ∃ c, early = Some c ∧ included c r).
Proof.
  intros Hjoin. destruct (path_coverage _ _ _ _ _ Hjoin) as [Hboth Herr].
  split; last done. intros Hnormal. destruct (Hboth Hnormal) as (t & Ht & Hle).
  destruct yes as [a|], late as [b|]; try discriminate. injection Ht as <-.
  exists a, b. split; first done. split; first done.
  destruct (covered_by_join a b) as [[Ha Hae] [Hb Hbe]]. destruct Hle as [Hn He].
  repeat split; eauto.
Qed.

Section Timing.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable receivers : duo Id.
  Local Notation model := (paired_model limit fault receivers).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation result r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).
  Variable methods : length_slot -> runtime_action (sequence_state Id) Id (length_value limit).
  Local Notation active := (runtime_layer model (invoke_callback model) methods).
  Local Notation check Γ zs body r := (typed_regs active γ δ objects aux Γ zs body (result r)).
  Local Notation normal f := (negb (always_aborts f) = true).
  Local Notation failed f := (may_raise f = true).
  Local Notation action Γ Δ f x :=
    (∀ token, operation_typed γ token objects aux (hook_action fault f) Γ%list x
      (try_post Δ (λ e, (e,unknown)::Γ) (normal f) (λ e, e = fault ∧ failed f))).
  Implicit Types (Γ Δ : environment Σ (sequence_state Id) Id) (zs : list Z) (r : report).

  Lemma inferred_after Γ Δ zs i x f next a r :
    names Γ !! i = Some x -> names Δ = names Γ -> action Γ Δ f x ->
    check_scope (length (names Γ)) (length zs) next = true ->
    (∀ p, a = Some p -> check Δ zs next p) ->
    after_report f a = Some r ->
    check Γ zs (Call (MayRaiseAfter f) i next) r.
  Proof.
    intros Hi Hnames Hact Hscope Hnext Hreport.
    have Hfinish := finish_action γ δ objects aux (hook_action fault f)
      fault x Γ Δ _ _ (raise_fault fault γ η) Hact.
    rewrite /after_report in Hreport. destruct (always_aborts f).
    - injection Hreport as <-. eapply TyCall with (x := x) (Δ := unreachable Γ);
        [done|apply same_unreachable_names| |].
      + eapply operation_evidence; [exact Hfinish|done|].
        intros w [[]|e].
        * by iIntros "[%Hnormal _]".
        * by iIntros "[%He _]".
      + eapply type_unreachable; [done|exact Hi|done].
    - destruct a as [p|]; last discriminate. injection Hreport as <-.
      eapply TyCall with (x := x) (Δ := Δ); [done|done| |].
      + eapply operation_evidence; [exact Hfinish|done|].
        intros w [[]|e]; [by iIntros "[_ $]"|by iIntros "[%He _]"].
      + eapply weaken_inferred; [apply added_error|by apply Hnext].
  Qed.

  Lemma inferred_after_catch Γ Δ zs i x f yes no a b c r :
    names Γ !! i = Some x -> names Δ = names Γ -> action Γ Δ f x ->
    (∀ p, a = Some p -> check Δ zs yes p) ->
    (∀ p, b = Some p -> check ((fault,unknown)::Δ) zs no p) ->
    (∀ p, c = Some p -> check ((fault,unknown)::Γ) zs no p) ->
    after_paths f a b c = Some r ->
    check Γ zs (TryCall (MayRaiseAfter f) i yes no) r.
  Proof.
    intros Hi Hnames Hact Hnormal Hlate Hearly Hreport.
    destruct (after_coverage _ _ _ _ _ Hreport) as [Hboth Herr].
    eapply TyTryCall with (x := x) (Δ := Δ) (N := normal f) (P := λ e, e = fault)
      (D := caught_env Γ Δ (normal f) (failed f)); [done|done|done| | | |].
    - apply finish_action; [apply raise_fault|done].
    - intros e _. by apply caught_names.
    - intros Hreturn. destruct (Hboth Hreturn) as (p & q & Hp & Hq & Hle & _).
      by eapply weaken_inferred; [exact Hle|apply Hnormal].
    - intros e ->. apply type_caught; first done.
      + intros Hreturn. destruct (Hboth Hreturn) as (p & q & Hp & Hq & _ & Hle).
        by eapply weaken_inferred; [exact Hle|apply Hlate].
      + intros Herror. destruct (Herr Herror) as (p & Hp & Hle).
        by eapply weaken_inferred; [exact Hle|apply Hearly].
  Qed.
End Timing.
