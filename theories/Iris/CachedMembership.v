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
From SnakeEyes.Runtime Require Import TemporaryKey SetMembership MergeCount.
From SnakeEyes.Iris Require Import Keyed TemporaryKey MergeSet MergeCount HashReentry.

Section Execute.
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

  Context {maximum : Z}.
  Variable mutate : bool.
  Variable current : Id -> option (hash_value maximum).
  Variable view : cache_view Id.
  Variable negative : Id.
  Variable evidence : Id -> iProp Σ.
  Variable base : collection_model state Id Id.
  Local Notation source := (reads γ η κ ζ view evidence).
  Local Notation argument := (CachedSource.input γ evidence).
  Local Notation collections := (merge_factory view classes target exc base).
  Local Notation model := (tables (callback classes target mutate current) negative).
  Local Notation first frozen := (set_call collections frozen).
  Local Notation query := (key_call model (ContainsKey SetTable)).
  Local Notation release := (λ (_ : Id) (_ : option Id) (before after : state), after = before).
  Local Notation tested := (λ _ : Id, emp%I).
  Local Notation make frozen := (from_cache γ η κ ζ δ view classes target exc frozen).
  Local Notation check := (HashReentry.lookup γ η κ ζ δ classes target mutate current).
  Local Notation vacant := (reservation γ η κ ζ classes target δ exc).
  Local Notation mid w frozen xs := (copied classes target w frozen xs).
  Local Notation result w frozen xs key :=
    (modified classes target mutate (mid w frozen xs) key).

  Lemma execute src key w frozen :
    callable collections model frozen (Some src) key w ->
    source -∗ argument src (Some src) -∗ hold key -∗ runtime w None ==∗
    ∃ out after, ⌜membership collections model release frozen (Some src) key w out after⌝ ∗
      argument src (Some src) ∗ hold key ∗ runtime after (pending out).
  Proof.
    iIntros (Hready) "#Hsource Hp Hq Hw".
    iMod (perform_tested runtime argument own own own (@eq (option Id)) tested
      (SetMembership.allowed model) (first frozen) query release (make frozen) check (graph_drop γ)
      src key (Some src) key w Hready
      (realize_from_cache γ η κ ζ δ view classes target exc frozen)
      (HashReentry.realize_lookup γ η κ ζ δ classes target mutate current) (realize_drop γ)
      with "[] [] [] [] Hp [Hq] Hw") as (out) "(Hp & [_ Hq] & H)".
    - by iApply (MergeSet.constructor_spec γ η κ ζ δ view classes target exc evidence base frozen).
    - iApply lookup_correct.
    - iApply factory_release.
    - iIntros "!>" (h x) "Hx". iFrame. by auto.
    - by iFrame.
    - iDestruct "H" as (after Hstep) "Hw". iModIntro. iExists out,after. by iFrame.
  Qed.

  Lemma lookup_copy w frozen src xs key :
    read view w src = Some xs ->
    source -∗ argument src (Some src) -∗ hold key -∗ vacant w None ==∗
    ∃ out, ⌜out = observed mutate current frozen xs key⌝ ∗
      argument src (Some src) ∗ hold key ∗ installed (result w frozen xs key) (pending out).
  Proof.
    iIntros (Hread) "#Hsource Hp Hq Hv".
    iDestruct (bi.sep_elim_l with "Hv") as %Hgiven.
    destruct (check_copy classes target mutate current view exc negative base release w
      frozen src xs key (result w frozen xs key) Hread Hgiven ltac:(done)) as [Hok Hexact].
    iMod (execute src key w frozen Hok with "Hsource Hp Hq [Hv]")
      as (out after Hstep) "(Hp & Hq & Hw)"; first by iLeft.
    apply Hexact in Hstep as [-> ->].
    have Hreg := proj1 (modified_ready classes target mutate _ _ key
      (compact_ready classes target w frozen xs)).
    iDestruct (present_target γ η κ ζ δ classes target exc _ _ Hreg with "Hw") as "Hw".
    iModIntro. iExists _. by iFrame.
  Qed.

  Lemma skip_copy w frozen src key :
    source -∗ argument src (Some src) -∗ hold key -∗ installed w None ==∗
    ∃ out : api_result bool Id, ⌜out = Raised exc⌝ ∗
      argument src (Some src) ∗ hold key ∗ installed w (pending out).
  Proof.
    iIntros "#Hsource Hp Hq Hw".
    iDestruct (installed_used with "Hw") as %Hused.
    iDestruct (readable γ η κ ζ δ view classes target exc evidence src w
      with "Hsource [Hw] Hp") as %(xs & Hread & _); first by iRight.
    have Hmake := merge_exhausted view classes target exc base w frozen src xs Hread Hused.
    have [Hok Hexact] := first_failed (SetMembership.allowed model) (first frozen) query release
      (Some src) key w exc w Hmake.
    iMod (execute src key w frozen Hok with "Hsource Hp Hq [Hw]") as (out after Hstep)
      "(Hp & Hq & Hw)"; first by iRight.
    apply Hexact in Hstep as [-> ->].
    iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _ Hused)) in "Hw".
    iModIntro. iExists (Raised exc). by iFrame.
  Qed.
End Execute.
