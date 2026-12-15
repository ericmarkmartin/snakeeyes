From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Mutation SequenceStorage
  DictStorage SetStorage LinearSet SetFactory SetFamily.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles ObjectCall Keyed Mutation
  SetStorage SetState SetFactory FactoryMeasure SetFamily SetQuery LinearAdd LinearRemoval.
From SnakeEyes.Runtime Require Import Collections TemporaryKey SetFold TupleSnapshot TupleSet
  SetMembership.
From SnakeEyes.Iris Require Import Realization TemporaryKey TupleSnapshot TupleSet FactoryFamily
  SetRealization.

Section Membership.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id),
            !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ ζ δ : gname.
  Context {limit : Z}.
  Variable common : hash_value limit.
  Variable classes : set_classes Id.
  Variables target exc negative : Id.
  Local Notation state := (set_world Id).
  Local Notation runtime := (factory_runtime γ η κ ζ classes target δ exc).
  Local Notation installed := (set_runtime γ η κ ζ δ target exc).
  Local Notation own := (graph_handle γ).
  Local Notation m := (family classes common target negative exc).
  Implicit Types (w : state) (err : option Id).

  Variable tuple_class : Id.
  Variable base : collection_model state Id Id.
  Local Notation source := (tuple_factory common classes target exc tuple_class base).
  Local Notation first frozen := (set_call source frozen).
  Local Notation query := (key_call m (ContainsKey SetTable)).
  Local Notation release := (λ (_ : Id) (_ : option Id) (before after : state), after = before).
  Local Notation tested := (λ _ : Id, emp%I).
  Local Notation make frozen :=
    (from_tuple γ η κ ζ common target δ classes exc tuple_class frozen).
  Local Notation check := (contains γ η κ ζ common).
  Local Notation input q := (tuple_source γ tuple_class q).
  Local Notation hold := (root γ).
  Local Notation vacant := (reservation γ η κ ζ classes target δ exc).
  Local Notation result w frozen xs := (built common target classes w frozen xs).
  Implicit Types (src : option Id) (q : Qp) (frozen : bool) (key : Id).

  Lemma execute q src key w frozen :
    callable source m frozen src key w ->
    input q src src -∗ hold key -∗ runtime w None ==∗
    ∃ out after, ⌜membership source m release frozen src key w out after⌝ ∗
      input q src src ∗ hold key ∗ runtime after (pending out).
  Proof.
    iIntros (Hready) "Hp Hq Hw".
    iMod (perform_tested runtime (input q) own own own (@eq (option Id)) tested
      (SetMembership.allowed m) (first frozen) query release (make frozen) check (graph_drop γ)
      src key src key w Hready
      (realize_from_tuple γ η κ ζ common target δ classes exc tuple_class frozen)
      (realize_contains γ η κ ζ common) (realize_drop γ)
      with "[] [] [] [] Hp [Hq] Hw") as (out) "(Hp & [_ Hq] & H)".
    - iApply from_tuple_correct.
    - iApply factory_contains.
    - iApply factory_release.
    - iIntros "!>" (h x) "Hx". iFrame. by auto.
    - by iFrame.
    - iDestruct "H" as (after Hstep) "Hw". iModIntro. iExists out,after. by iFrame.
  Qed.

  Lemma lookup_tuple q src key w frozen xs :
    source_items tuple_class (SetFactory.heap w) src = Some xs ->
    input q src src -∗ hold key -∗ vacant w None ==∗
    ∃ out, ⌜out = Returned (bool_decide (key ∈ xs))⌝ ∗
      input q src src ∗ hold key ∗ installed (result w frozen xs) (pending out).
  Proof.
    iIntros (Hread) "Hp Hq Hv". iDestruct (bi.sep_elim_l with "Hv") as %Hgiven.
    destruct (tuple_contains common classes target exc tuple_class negative base release
      w frozen src xs key (result w frozen xs) Hread Hgiven ltac:(done)) as [Hok Hexact].
    iMod (execute q src key w frozen Hok with "Hp Hq [Hv]") as (out after Hstep) "(Hp & Hq & Hw)".
    { by iLeft. }
    apply Hexact in Hstep as [-> ->].
    have Hused := proj1 (built_placed common target classes w frozen xs).
    iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _ Hused)) in "Hw".
    iModIntro. iExists (Returned (bool_decide (key ∈ xs))). by iFrame.
  Qed.

  Lemma skip_lookup q src key w frozen :
    input q src src -∗ hold key -∗ installed w None ==∗
    ∃ out : api_result bool Id, ⌜out = Raised exc⌝ ∗
      input q src src ∗ hold key ∗ installed w (pending out).
  Proof.
    iIntros "Hp Hq Hw".
    iDestruct (installed_used with "Hw") as %Hused.
    iDestruct (input_readable γ η κ ζ target δ classes exc tuple_class q src w
      with "[Hw] Hp") as %[xs Hread]; first by iRight.
    have Hmake := direct_exhausted common classes target exc tuple_class base _ frozen _ _ Hread Hused.
    have [Hok Hexact] := first_failed (SetMembership.allowed m) (first frozen) query release
      src key w exc w Hmake.
    iMod (execute q src key w frozen Hok with "Hp Hq [Hw]") as (out after Hstep) "(Hp & Hq & Hw)".
    { by iRight. }
    apply Hexact in Hstep as [-> ->].
    iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _ Hused)) in "Hw".
    iModIntro. iExists (Raised exc). by iFrame.
  Qed.
End Membership.
