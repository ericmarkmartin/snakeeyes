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

Section Query.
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

  Lemma project_factory {A B : Type} (f : state -> A -> B) w err a Φ :
    runtime w err -∗ (runtime w err -∗ Φ (f w a)) -∗
    run (read_set γ η κ ζ f) a Φ.
  Proof.
    rewrite !factory_storage. iDestruct 1 as (rs) "[Hs Hrest]". iIntros "Hk".
    iApply (run_storage_read store (λ w a, Some (f w a)) w rs a (f w a) _ eq_refl with "Hs").
    iIntros "Hs". iApply "Hk". iExists rs. by iFrame.
  Qed.

  Context {maximum : Z}.
  Local Notation hash := (hash_value maximum).
  Variable compute : Id -> effect state hash Id.
  Variable negative : Id.
  Local Notation m := (probes compute negative).
  Local Notation impl := (tables compute negative).
  Local Notation family := (table_family storage SetTable).
  Local Notation action := (ContainsKey SetTable).

  Definition row_result w (a : Id * Id * hash) : api_result (option (Id * Id)) Id :=
    Returned (found (saved (table w a.1.1)) a.1.2 a.2).
  Definition read_row := read_set γ η κ ζ row_result.

  Lemma read_row_correct :
    ⊢ known_spec m SetTable runtime hold family read_row.
  Proof.
    iIntros "!>" (x key h w [_ Hvalid]) "Hx Hkey Hw".
    iApply (project_factory _ _ _ _ _ with "Hw"). iIntros "Hw". iExists w. iFrame.
    iPureIntro. by apply (known_at compute negative _ _ _ _ Hvalid).
  Qed.

  Variable hash_key : binding Σ Id (api_result hash Id).
  Definition query := lookup_binding hash_key read_row.
  Definition resident := project_binding query fst.
  Definition contains := loan_binding (pair_binding identity_binding identity_binding)
    (key_binding resident).

  Definition safe :=
    forall w x key h mid, ready w x -> compute key w (Returned h) mid -> ready mid x.

  Lemma contains_correct :
    safe -> unary_spec runtime own compute hash_key -∗
    key_spec runtime own impl action contains.
  Proof.
    intros Hsafe. iIntros "#Hhash".
    iApply (export_key m storage runtime hold own action identity_binding
      (key_binding resident) with "[] []").
    - iApply logical_loan.
    - iApply (implement_contains m storage runtime hold SetTable with "[]").
      iApply (implement_projection m storage runtime hold SetTable fst with "[]").
      iApply (implement_lookup m SetTable runtime hold family hash_key read_row
        with "Hhash []").
      + intros before x key h after [_ Hvalid] Hrun.
        split; [done|exact (Hsafe _ _ _ _ _ Hvalid Hrun)].
      + iApply read_row_correct.
  Qed.

  Lemma realize_contains :
    realizable hash_key -> realizable contains.
  Proof.
    intros Hhash. apply realize_loan; first by apply realize_pair; apply realize_identity.
    apply realize_chain; last apply realize_pure.
    apply realize_chain; last apply realize_pure.
    apply realize_lookup; [exact Hhash|apply realize_read_set].
  Qed.
End Query.
