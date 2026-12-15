From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number SequenceStorage DictStorage
  HashProbe SetInsertion SetAdd SetRemoval SetStorage LinearSet LinearSearch LinearAdd.
From SnakeEyes.Iris Require Import Contract Argument Ownership SetExchange GraphHandles
  GraphRoots Loan LengthConversion Mutation TableLookup DictionaryState DictStorageRead
  DictStorageReference SetAdd SetState SetQuery.

Section Add.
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
  Local Notation hash := (hash_value maximum).
  Local Notation m := (probes common negative).
  Local Notation impl := (model common target negative exc).
  Local Notation good := (valid common target).
  Local Notation runtime := (set_runtime γ η κ ζ δ target exc).
  Local Notation receive := (graph_handle γ).

  Local Notation update := (edit_current γ η κ ζ δ target exc).
  Local Notation addition := (backend (Id := Id)).

  Definition retain : binding Σ Id unit := DictStorageReference.retain γ.

  Lemma retain_correct : ⊢ retain_spec runtime hold retain.
  Proof.
    iIntros "!>" (key w) "Hkey Hw".
    iDestruct (SetState.owned_live with "Hw Hkey") as %Hlive.
    iDestruct "Hw" as "[Hg Hrest]". iDestruct "Hg" as (rs) "[Hs He]".
    iApply (run_pin _ _ _ _ _ Hlive with "Hs"). iIntros "Hs Htemp". by iFrame.
  Qed.

  Definition link_change (a : Id * hash * set_slot) (p : set_payload Id) :=
    let t := linked (buckets p) a.2 a.1.1 a.1.2 in
    Some ([a.1.1],SetPayload t (pop_start p),([] : list Id),resize_request a.2 t).

  Definition grow_change (n : Z) (p : set_payload Id) :=
    Some (([] : list Id),SetPayload (expanded (buckets p) n) (pop_start p),
      ([] : list Id),(Returned tt : api_result unit Id)).

  Definition publish_key : binding Σ (Id * Id * hash * set_slot) (option Z) :=
    reindex_binding (edit γ η κ ζ link_change)
      (λ a : Id * Id * hash * set_slot, (a.1.1.1,(a.1.1.2,a.1.2,a.2))).
  Definition resize_key := edit γ η κ ζ grow_change.
  Definition commit_key := commit_binding publish_key resize_key (drop_input γ).

  Lemma run_publish w key slot (Φ : option Z -> iProp Σ) :
    good w target -> choice common w target key common = Some slot ->
    runtime w None -∗ hold key -∗
    (runtime (staged w target key common slot) None -∗ Φ (request w target key common slot)) -∗
    run publish_key (target,key,common,slot) Φ.
  Proof.
    iIntros (Hgood Hslot) "Hw Hkey Hk".
    have Hbal := proj1 (staged_ready _ _ _ _ _ _ Hgood Hslot).
    iApply (update link_change w None (key,common,slot) _ _ _ _ Φ eq_refl Hbal
      with "Hw [Hkey]"); first by rewrite /roots /=; iFrame.
    iIntros "Hw _". by iApply "Hk".
  Qed.

  Lemma run_resize w n xs (Φ : api_result unit Id -> iProp Σ) :
    ready common (table w target) xs -> runtime w None -∗
    (runtime (grow w target n) None -∗ Φ (Returned tt)) -∗ run resize_key (target,n) Φ.
  Proof.
    iIntros (Hready) "Hw Hk".
    have Hbal : balanced (current w target) []
      (SetPayload (expanded (table w target) n) (cursor w target)) [].
    { change (members (table w target) ≡ₚ members (expanded (table w target) n)).
      by rewrite (proj2 (grow_ready _ _ _ n Hready)). }
    iApply (update grow_change w None n _ _ _ _ Φ eq_refl Hbal with "Hw []"); first by rewrite /roots /=.
    iIntros "Hw _". by iApply "Hk".
  Qed.

  Lemma commit_correct :
    ⊢ reachable_commit_spec m addition impl runtime hold commit_key.
  Proof.
    iIntros "!>" (x key h start before d w Hstart Hhash Hgood Hsearch) "Hx Hkey Hw".
    have Hx := proj1 Hgood. subst x. destruct Hhash as [Heq _]. injection Heq as ->.
    apply (choose_at common target negative before target key common Hgood) in Hsearch as [-> ->].
    destruct (choice common before target key common) as [slot|] eqn:Hslot.
    - iApply (run_publish _ _ _ _ Hgood Hslot with "Hw Hkey"). iIntros "Hw".
      have [_ [Hreg [xs [Hready _]]]] := staged_ready _ _ _ _ _ _ Hgood Hslot.
      have Hcommit := committed common negative before target key common slot (proj1 (proj2 Hgood)).
      destruct (request before target key common slot) as [n|] eqn:Hreq.
      + iApply (run_resize _ n _ _ Hready with "Hw"). iIntros "Hw".
        iExists (grow (staged before target key common slot) target n). iFrame.
        iPureIntro. apply Hcommit. by rewrite /updated Hreq.
      + iExists (staged before target key common slot). iFrame.
        iPureIntro. apply Hcommit. by rewrite /updated Hreq.
    - iPoseProof (SetState.deferred_drop γ η κ ζ δ target exc) as "#Hdrop".
      iApply (run_wand (drop_input γ) with "(Hdrop Hkey Hw)"). iIntros (_) "H".
      iDestruct "H" as (after ->) "Hw". iExists before. by iFrame.
  Qed.

  Definition insert := add_binding (hash_key common) retain (read_slot γ η κ ζ common) commit_key.
  Definition add := loan_binding (pair_binding identity_binding identity_binding) insert.

  Lemma insert_correct :
    ⊢ table_spec runtime hold good (SetAdd.insert m addition) insert.
  Proof.
    iApply (implement_reachable_add m addition impl runtime hold _ _ _ _ (stable _ _ _)
      with "[] [] [] []").
    - iApply SetQuery.hash_correct.
    - iApply retain_correct.
    - iApply read_slot_correct.
    - iApply commit_correct.
  Qed.

  Lemma add_correct : ⊢ set_add_spec runtime receive impl add.
  Proof.
    iApply (export_add m addition impl runtime hold receive identity_binding insert with "[] []").
    - iApply logical_loan.
    - iApply insert_correct.
  Qed.
End Add.
