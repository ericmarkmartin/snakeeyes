From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length Safety.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Tracing.
From SnakeEyes.Iris Require Import RootList Collection Tracing GraphBootstrap.

Definition sequence_start `{Countable Id} (h : object_heap Id) x header family items :=
  SequenceState (SequenceWorld h {[x := (header,Published family items)]})
    {[sequence_class header := StoredLength]}.

Section Initial.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable h : object_heap Id.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Local Notation model := (sequence_model limit fault).
  Local Notation start := (sequence_start h x header family items).
  Local Notation phase := (Published family items).

  Lemma initial_consistent :
    object_at h x (sequence_record header phase) -> consistent (storage start).
  Proof.
    intros Hx y hdr p Hy. simpl in Hy. apply lookup_singleton_Some in Hy.
    destruct Hy as [-> [= <- <-]]. exact Hx.
  Qed.

  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.

  (* Both kinds of return convention start with the same single
     rooted receiver, mutable published row and reserved error. *)
  Lemma bootstrap_sequence :
    heap_closed h -> object_at h x (sequence_record header phase) -> live h fault ->
    ⊢ |==> ∃ γ η,
      list_roots γ [x] ∗ graph_runtime objects γ id (sequence_extra fault γ η) start None ∗
      evidence (initial γ η x header family items (Some StoredLength)) start.
  Proof.
    intros Hclosed Hx Hfault.
    iMod (bootstrap_graph h ∅ Hclosed) as (γ) "([Hs Hfacts] & _ & _)".
    { intros y Hy. multiset_solver. }
    iMod (root_acquire γ h ∅ x (ex_intro _ _ Hx) with "Hs") as "[Hs Hx]".
    iMod (root_acquire γ h _ fault Hfault with "Hs") as "[Hs Hfault]".
    have Hlookup : records h !! x = Some (sequence_record header phase)
      by rewrite /records lookup_omap Hx.
    iDestruct (big_sepM_lookup _ _ _ _ Hlookup with "Hfacts") as "Hd".
    iMod (ghost_map_alloc ({[x := (header,phase)]} : gmap Id (sequence_entry Id)))
      as (η) "[Ha Hrow]".
    iEval (rewrite big_sepM_singleton) in "Hrow".
    iModIntro. iExists γ, η.
    iSplitL "Hx"; first by rewrite /list_roots big_sepL_singleton.
    iSplitL "Hs Hfault Ha".
    { rewrite state_store. iExists _. iFrame "Hfault".
      rewrite /sequence_store. iFrame "Hs Ha".
      iPureIntro. by apply initial_consistent. }
    rewrite /evidence /initial big_sepL_singleton /= /sequence_type /published /payload_fact.
    iFrame "Hd Hrow". iPureIntro. by rewrite /slot_evidence /= lookup_singleton_eq.
  Qed.

  Theorem sequence_state_adequacy body
      (Q : object_names -> gname -> postcondition Σ (sequence_state Id) Id)
      (φ : outcome Id -> machine_state (sequence_state Id) Id -> Prop) :
    heap_closed h -> object_at h x (sequence_record header phase) -> live h fault ->
    (∀ γ η δ, typed model γ δ objects (sequence_extra fault γ η)
      (initial γ η x header family items (Some StoredLength)) body (Q γ η)) ->
    (∀ γ η after out,
      graph_runtime objects γ id (sequence_extra fault γ η) after (pending_error out) -∗
      Q γ η after out -∗ ⌜φ out (after,pending_error out)⌝) ->
    adequate (Λ := palladium model) NotStuck (Running [x] body) (start,None) φ.
  Proof.
    intros Hclosed Hx Hfault Htyped Hpost. apply (typed_state_adequacy model objects Σ).
    iIntros (δ). iMod (bootstrap_sequence Hclosed Hx Hfault) as (γ η) "(Hroots & Hw & Henv)".
    iModIntro. iExists γ, (sequence_extra fault γ η),
      (initial γ η x header family items (Some StoredLength)), (Q γ η).
    iFrame "Hroots Hw Henv". iSplit; first done. iSplit; first by iPureIntro; apply Htyped.
    iIntros (after out) "Hr HQ". by iApply (Hpost γ η after out with "Hr HQ").
  Qed.

  Theorem sequence_adequacy body (φ : outcome Id -> Prop) :
    heap_closed h -> object_at h x (sequence_record header phase) -> live h fault ->
    (∀ γ η δ, typed model γ δ objects (sequence_extra fault γ η)
      (initial γ η x header family items (Some StoredLength)) body (observed φ)) ->
    adequate (Λ := palladium model) NotStuck (Running [x] body) (start,None) (λ out _, φ out).
  Proof.
    intros Hclosed Hx Hfault Htyped.
    eapply sequence_state_adequacy with (Q := λ _ _, observed φ);
      [done|done|done|exact Htyped|].
    by iIntros (γ η after out) "_ $".
  Qed.
End Initial.
