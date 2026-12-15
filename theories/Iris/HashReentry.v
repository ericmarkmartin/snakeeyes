From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictWalk DictStorage HashProbe SetStorage LinearSet SetFactory CachedSet CachedSource MergeSet.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization SequenceStorage DictStorage SetStorage SetState.
From SnakeEyes.Iris Require Import SetExchange CachedSource.
From SnakeEyes.Iris Require Import ObjectCall Collections SetFactory FactoryMeasure CachedSet.
Require SnakeEyes.Iris.TupleSet.
From SnakeEyes.Runtime Require Import Mutation TableLookup CachedLookup.
From SnakeEyes.Iris Require Import Loan Effects HashProbe Mutation TableLookup
  RealizeEffects RealizePublication DictLookupRealization StorageRead.
From SnakeEyes.Runtime Require Import OnError SetRemoval LinearRemoval CachedMembership HashReentry.
From SnakeEyes.Iris Require Import DictionaryState SetExchange ReleaseAll LinearRemoval
  SetRealization FactoryFamily CachedLookup.

Section Reentry.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Local Notation state := (set_world Id).
  Local Notation store := (set_store γ η κ ζ).
  Local Notation hold := (root γ).
  Implicit Types (w : state) (xs : cache Id) (x src : Id) (q : Qp) (frozen : bool).
  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable classes : set_classes Id.
  Variables target exc : Id.
  Local Notation runtime := (factory_runtime γ η κ ζ classes target δ exc).
  Local Notation installed := (set_runtime γ η κ ζ δ target exc).
  Local Notation own := (graph_handle γ).

  Local Notation clear := (LinearRemoval.clear γ η κ ζ (Id := Id)).
  Local Notation pin := (graph_pin γ).
  Local Notation drop := (graph_drop γ).
  Local Notation release := (drop_input γ).
  Local Notation drain := (drain_binding release).
  Local Notation cell := (Some target).
  Local Notation raise := (graph_raise γ δ).
  Variable mutate : bool.
  Local Notation present := (alias classes target mutate).
  Local Notation inspect := (read_set γ η κ ζ present).
  Local Notation result w key := (modified classes target mutate w key).

  (* Clearing needs only a registered payload. The rows can have
     different hashes. Each detached edge becomes an independent root
     for the existing release loop. Collection is deferred. *)
  Lemma discard_all items w :
    roots γ items -∗ installed w None -∗
    run drain items (λ _, installed w None).
  Proof.
    induction items as [|item items IH]; first by iIntros "_ $".
    iIntros "[Hx Hitems] Hw".
    iPoseProof (SetState.deferred_drop γ η κ ζ δ target exc) as "#Hdrop".
    iApply (run_wand release with "(Hdrop Hx Hw)").
    iIntros (_) "H". iDestruct "H" as (after ->) "Hw". by iApply (IH with "Hitems Hw").
  Qed.

  Lemma clear_stored w :
    installed w None -∗ run clear target (λ _, installed (cleared w target) None).
  Proof.
    iIntros "Hw".
    iApply (edit_current γ η κ ζ δ target exc reset_change w None tt _ _ _ _ _
      eq_refl (balanced_clear _) with "Hw []"); first by rewrite /roots /=.
    iIntros "Hw Hkeys". by iApply (discard_all with "Hkeys Hw").
  Qed.

  (* The callback borrows a new root through the alias. This temporary
     is separate from the caller's owned constructor result. *)
  Definition via_alias : binding Σ unit unit.
  Proof.
    refine {| run := λ _ Φ, run pin cell (λ _, run clear target (λ _, run drop cell Φ)) |}.
    iIntros (u Φ Ψ) "H Hk". iApply (run_wand pin with "H"). iIntros (_) "H".
    iApply (run_wand clear with "H"). iIntros (_) "H". by iApply (run_wand drop with "H Hk").
  Defined.

  Lemma realize_alias : realizable via_alias.
  Proof.
    iIntros (u Φ) "H". iMod (realize_pin γ cell _ with "H") as (_) "H".
    iMod (SetRealization.realize_clear γ η κ ζ target _ with "H") as (_) "H".
    by iApply (realize_drop γ cell).
  Qed.

  Lemma target_live w :
    installed w None -∗ ⌜live (SetState.heap w) target⌝.
  Proof.
    rewrite SetState.state_storage. iDestruct 1 as (rs h p) "(Hs & Hfact & _)".
    iDestruct (set_lookup with "Hs Hfact") as %Hrow.
    iDestruct "Hs" as "(_ & _ & %Hconsistent)".
    iPureIntro. exists (set_record h p). exact (proj2 (proj2 (Hconsistent _ _ _ Hrow))).
  Qed.

  Lemma run_alias w :
    installed w None -∗ run via_alias tt (λ _, installed (cleared w target) None).
  Proof.
    iIntros "Hw". iDestruct (target_live with "Hw") as %Hlive.
    iDestruct "Hw" as "[Hg Hrest]". iDestruct "Hg" as (rs) "[Hs Herr]".
    iApply (run_pin γ _ _ target _ Hlive with "Hs"). iIntros "Hs Hx".
    iPoseProof (clear_stored w with "[Hs Herr Hrest]") as "Hclear".
    { iFrame "Hrest". iExists _. by iFrame. }
    iApply (run_wand clear with "Hclear"). iIntros (_) "[Hg Hrest]". iDestruct "Hg" as (later) "[Hs Herr]".
    iApply (run_drop γ _ _ target _ with "Hs Hx"). iIntros "Hs".
    iFrame "Hrest". iExists _. by iFrame.
  Qed.

  Definition before_hash : binding Σ Id unit.
  Proof.
    refine {| run := λ key Φ, run inspect key (λ b, if b then run via_alias tt Φ else Φ tt) |}.
    iIntros (key Φ Ψ) "H Hk". iApply (run_wand inspect with "H"). iIntros ([|]) "H".
    - by iApply (run_wand via_alias with "H Hk").
    - by iApply "Hk".
  Defined.

  Lemma run_before w key :
    runtime w None -∗ run before_hash key (λ _, runtime (result w key) None).
  Proof.
    iIntros "Hw".
    iApply (project_factory γ η κ ζ δ classes target exc present w None key _ with "Hw").
    iIntros "Hw". rewrite /modified. destruct (present w key) eqn:Halias; last done.
    iDestruct (present_target γ η κ ζ δ classes target exc w None
      (alias_registered _ _ _ _ _ Halias) with "Hw") as "Hw".
    iPoseProof (run_alias w with "Hw") as "Halias".
    iApply (run_wand via_alias with "Halias"). iIntros (_) "Hw". by iRight.
  Qed.

  Lemma realize_before : realizable before_hash.
  Proof.
    iIntros (key Φ) "H". iMod (realize_read_set γ η κ ζ present key _ with "H") as ([|]) "H".
    - by iApply (realize_alias tt).
    - by iExists tt.
  Qed.

  Lemma raise_key w key :
    hold key -∗ runtime w None -∗
    run raise (Some key) (λ _, hold key ∗ runtime w (Some key)).
  Proof.
    rewrite !factory_storage. iIntros "Hkey Hw".
    iDestruct "Hw" as (rs) "(Hs & He & Htoken & Herr)".
    iDestruct (set_root_live with "Hs Hkey") as %Hlive.
    iDestruct "Hs" as "[[[Hseq [Hs Hp]] Hdict] Hsets]".
    iApply (run_install γ δ _ rs key _ Hlive with "Hs Herr"). iIntros "Hs Herr".
    iFrame "Hkey". rewrite factory_storage. iExists _. rewrite /set_store /dictionary_store /sequence_store. by iFrame.
  Qed.

  Context {maximum : Z}.
  Local Notation hash := (hash_value maximum).
  Variable current : Id -> option hash.
  Local Notation action := (callback classes target mutate current).

  Definition hash_key : binding Σ Id (api_result hash Id).
  Proof.
    refine {| run := λ key Φ, run before_hash key (λ _, match current key with
      | Some h => Φ (Returned h)
      | None => run raise (Some key) (λ _, Φ (Raised key))
      end) |}.
    iIntros (key Φ Ψ) "H Hk". iApply (run_wand before_hash with "H").
    iIntros (_) "H". destruct (current key) as [h|].
    - by iApply "Hk".
    - iApply (run_wand raise with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma hash_correct : ⊢ unary_spec runtime own action hash_key.
  Proof.
    iIntros "!>" (x key w) "[-> Hkey] Hw".
    iPoseProof (run_before w key with "Hw") as "H".
    iApply (run_wand before_hash with "H"). iIntros (_) "Hw".
    destruct (current key) as [h|] eqn:Hcode.
    - iExists (result w key). iFrame. iSplit; last done.
      iPureIntro. by rewrite /callback /answer Hcode.
    - iPoseProof (raise_key _ _ with "Hkey Hw") as "H".
      iApply (run_wand raise with "H"). iIntros (_) "[Hkey Hw]".
      iExists (result w key). iFrame. iSplit; last done.
      iPureIntro. by rewrite /callback /answer Hcode.
  Qed.

  Lemma realize_hash : realizable hash_key.
  Proof.
    iIntros (key Φ) "H". iMod (realize_before key _ with "H") as (_) "H".
    destruct (current key) as [h|].
    - by iExists (Returned h).
    - iMod (realize_raise γ δ (Some key) _ with "H") as (_) "H". by iExists (Raised key).
  Qed.

  Definition lookup := contains γ η κ ζ hash_key.

  Lemma lookup_correct negative :
    ⊢ key_spec runtime own (tables action negative) (ContainsKey SetTable) lookup.
  Proof.
    iApply (contains_correct γ η κ ζ δ classes target exc action negative hash_key
      (callback_safe classes target mutate current) with "[]").
    iApply hash_correct.
  Qed.

  Lemma realize_lookup : realizable lookup.
  Proof. apply CachedLookup.realize_contains, realize_hash. Qed.
End Reentry.
