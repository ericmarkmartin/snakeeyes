From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number SequenceStorage DictStorage
  Mutation HashProbe SetRemoval SetStorage SetResident LinearSet LinearSearch LinearRemoval.
From SnakeEyes.Iris Require Import Contract Argument Ownership SetExchange GraphIndicator
  GraphHandles Loan Publication ObjectCall Mutation TableLookup DictionaryState SetRemoval
  SetState SetQuery.

Section Removal.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id),
            !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ ζ δ : gname.
  Variable target exc : Id.
  Local Notation state := (set_world Id).
  Local Notation hold := (root γ).
  Implicit Types (w : state) (x key : Id).
  Context {maximum : Z}.
  Variable common : hash_value maximum.
  Variable negative : Id.
  Local Notation m := (probes common negative).
  Local Notation impl := (model common target negative exc).
  Local Notation runtime := (set_runtime γ η κ ζ δ target exc).
  Local Notation receive := (graph_handle γ).
  Local Notation read := (read_set γ η κ ζ).
  Local Notation project := (SetState.read_current γ η κ ζ δ target exc).

  Local Notation r := (removal exc).
  Local Notation update := (edit_current γ η κ ζ δ target exc).
  Local Notation drop := (drop_input γ).
  Local Notation denotes := (@eq (option Id)).

  Definition reset_change (_ : unit) (p : set_payload Id) :=
    Some (([] : list Id),SetPayload (empty_table (O := Id) 0) (pop_start p),values p,values p).
  Definition reset := reindex_binding (edit γ η κ ζ reset_change) (λ x, (x,tt)).
  Definition clear := loan_binding identity_binding (clear_binding reset drop).

  Lemma reset_correct :
    ⊢ detach_spec m r impl runtime hold reset.
  Proof.
    iIntros "!>" (x w [-> [Hreg _]]) "Hx Hw".
    iApply (update reset_change w None tt _ _ _ _ _ eq_refl (balanced_clear _)
      with "Hw []"); first by rewrite /roots /=.
    iIntros "Hw Hkeys". iExists (cleared w target). iFrame.
    iSplit; first done. iPureIntro. by apply replace_at.
  Qed.

  Lemma clear_correct : ⊢ set_clear_spec runtime receive impl clear.
  Proof.
    iApply (export_clear m r impl runtime hold receive identity_binding
      (clear_binding reset drop) with "[] []").
    - iApply logical_loan.
    - iApply (implement_clear m r impl runtime hold reset drop with "[] []").
      + iApply reset_correct.
      + iApply SetState.deferred_drop.
  Qed.

  Definition remove_change key (p : set_payload Id) :=
    match locate (buckets p) key with
    | None => None
    | Some i =>
        Some (([] : list Id),SetPayload (unlinked (buckets p) i) (pop_start p),[key],tt)
    end.
  Definition remove := edit γ η κ ζ remove_change.
  Definition discard := loan_binding (pair_binding identity_binding identity_binding)
    (discard_binding (resident γ η κ ζ common) (detach_one remove drop)).

  Lemma remove_correct :
    ⊢ withdraw_spec m r impl runtime hold remove.
  Proof.
    iIntros "!>" (x key w Hgood Hactive) "Hx Hw".
    have [Hx [Hreg [xs Hprefix]]] := Hgood. subst x.
    have Hkey := proj1 (active_member common (table w target) xs key Hprefix) Hactive.
    destruct (locate_member common _ _ _ Hprefix Hkey) as (i & Hindex & Hread).
    have Hbalance := proj1 (removal_transfer common target w target i key
      (cursor w target) Hgood Hread).
    have Hchange : remove_change key (current w target) =
      Some ([],SetPayload (unlinked (table w target) i) (cursor w target),[key],tt).
    { rewrite /remove_change. by rewrite /table in Hindex; rewrite Hindex. }
    iApply (update remove_change w None key _ _ _ tt _ Hchange Hbalance with "Hw []").
    { by rewrite /roots /=. }
    iIntros "Hw Hkey". iExists (removed w target i (cursor w target)). iFrame.
    iDestruct "Hkey" as "[Hkey _]". iFrame. iPureIntro.
    exists i. split; first done. by apply replace_at.
  Qed.

  Lemma discard_correct : ⊢ key_spec runtime receive impl DiscardKey discard.
  Proof.
    iApply (export_key m impl runtime hold receive DiscardKey identity_binding
      (discard_binding (resident γ η κ ζ common) (detach_one remove drop)) with "[] []").
    - iApply logical_loan.
    - iApply (implement_discard m impl runtime hold _ _
        ltac:(by intros w x Hx)
        ltac:(intros w x key stored after Hx Hrun;
          by apply (resident_at_key common target negative w x key Hx) in Hrun as [_ ->])
        with "[] []").
      + iApply resident_correct.
      + iApply (implement_withdraw m r impl runtime hold remove drop with "[] []").
        * iApply remove_correct.
        * iApply SetState.deferred_drop.
  Qed.

  Definition peek := read (λ w x, next (table w x) (cursor w x)).
  Definition take_change i (p : set_payload Id) :=
    match resident_at (buckets p) i with
    | None => None
    | Some (_,key) =>
        Some (([] : list Id),SetPayload (unlinked (buckets p) i) (i + 1),[key],tt)
    end.
  Definition take := edit γ η κ ζ take_change.

  Definition raise_empty : binding Σ unit Id.
  Proof.
    refine {| run := λ _ Φ, run (graph_raise γ δ) (Some exc) (λ _, Φ exc) |}.
    iIntros (u Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Definition pop_one := pop_binding peek take raise_empty.
  Definition pop := loan_binding identity_binding (publish_binding pop_one publish_logical).

  Lemma peek_correct : ⊢ select_spec m r impl runtime hold peek.
  Proof.
    iIntros "!>" (x w _) "Hx Hw". iApply (project _ _ _ _ _ with "Hw").
    iIntros "Hw". by iFrame.
  Qed.

  Lemma take_correct : ⊢ extract_spec m r impl runtime hold take.
  Proof.
    iIntros "!>" (x w i key Hgood Hselected) "Hx Hw".
    have [Hx [Hreg _]] := Hgood. subst x.
    have Hread := next_member (table w target) (cursor w target) i key Hselected.
    have Hbalance := proj1 (removal_transfer common target w target i key (i + 1) Hgood Hread).
    have Hchange : take_change i (current w target) =
      Some ([],SetPayload (unlinked (table w target) i) (i + 1),[key],tt).
    { rewrite /take_change. by rewrite /table in Hread; rewrite Hread. }
    iApply (update take_change w None i _ _ _ tt _ Hchange Hbalance with "Hw []").
    { by rewrite /roots /=. }
    iIntros "Hw Hkey". iExists (removed w target i (i + 1)). iFrame.
    iDestruct "Hkey" as "[Hkey _]". iFrame. iPureIntro. by apply replace_at.
  Qed.

  Lemma missing_correct : ⊢ missing_spec m r impl runtime raise_empty.
  Proof.
    iIntros "!>" (x w _ _) "Hw".
    iDestruct (SetState.reserve_live with "Hw") as %Hlive.
    iPoseProof (graph_raise_spec γ δ SetState.heap (SetState.extra γ η κ ζ target exc)
      w None exc Hlive with "Hw") as "H".
    iApply (run_wand (graph_raise γ δ) with "H"). iIntros (_) "Hw". iExists w. by iFrame.
  Qed.

  Lemma pop_correct :
    ⊢ set_pop_spec runtime receive impl (owned_binding denotes receive pop).
  Proof.
    iApply (export_pop m r impl runtime hold receive receive denotes identity_binding
      pop_one publish_logical with "[] [] []").
    - iApply logical_loan.
    - iApply (implement_pop m r impl runtime hold peek take raise_empty with "[] [] []").
      + iApply peek_correct.
      + iApply take_correct.
      + iApply missing_correct.
    - iApply logical_publication.
  Qed.
End Removal.
