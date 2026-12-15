From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number Length ContainerSize Mutation
  SequenceStorage DictStorage SetStorage LinearSet LinearAdd LinearRemoval KeyedSize SetCount.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles Realization Keyed
  KeyedSize SetState LinearAdd LinearRemoval SetRealization SetRun SetCount.

Section Measure.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id),
            !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ ζ δ : gname.
  Variable target exc : Id.
  Variable maximum : Z.
  Context {limit : Z}.
  Variable common : hash_value limit.
  Variable negative : Id.
  Local Notation m := (model common target negative exc).
  Local Notation good := (valid common target).
  Local Notation runtime := (set_runtime γ η κ ζ δ target exc).
  Local Notation hold := (root γ).
  Local Notation receive := (graph_handle γ).
  Local Notation view := (sizes maximum (Id := Id)).
  Local Notation read := (size γ η κ ζ maximum).
  Local Notation change := (λ w x (_ : Id), good w x).
  Local Notation action op := (measure view SetEntries op).
  Local Notation allowed op := (can_measure change view SetEntries op).

  Definition add_size := measure_binding (add γ η κ ζ common) read.
  Definition discard_size := measure_binding (discard γ η κ ζ common) read.

  Lemma add_size_correct :
    ⊢ keyed_spec runtime receive receive (allowed (add_key m)) (action (add_key m)) add_size.
  Proof.
    iApply (implement_measure with "[] []").
    - iApply add_correct.
    - iApply size_correct.
  Qed.

  Lemma discard_size_correct :
    ⊢ keyed_spec runtime receive receive (allowed (key_call m DiscardKey))
      (action (key_call m DiscardKey)) discard_size.
  Proof.
    iApply (implement_measure with "[] []").
    - iApply discard_correct.
    - iApply size_correct.
  Qed.

  Lemma realize_add_size : realizable add_size.
  Proof. apply realize_measure; [apply realize_add|apply realize_size]. Qed.

  Lemma realize_discard_size : realizable discard_size.
  Proof. apply realize_measure; [apply realize_discard|apply realize_size]. Qed.

  Lemma run_add_size w x key :
    good w x -> (add_count w x key <= maximum)%Z ->
    hold x -∗ hold key -∗ runtime w None ==∗
    ∃ n : length_value maximum, ⌜length_Z n = add_count w x key⌝ ∗
      hold x ∗ hold key ∗ runtime (inserted common w x key) None.
  Proof.
    iIntros (Hgood Hbound) "Hx Hk Hw".
    destruct (add_measure maximum common target negative exc w x key Hgood Hbound)
      as [Hview [n [Hn Hexact]]].
    iMod (perform_keyed γ η κ ζ δ target exc (allowed (add_key m)) (action (add_key m))
      add_size x key w _ _ (conj Hgood Hview) Hexact realize_add_size
      with "[] Hx Hk Hw") as (reply ->) "H".
    - iApply add_size_correct.
    - iModIntro. iExists n. by iFrame.
  Qed.

  Lemma run_discard_size w x key :
    good w x -> (cardinal w x <= maximum)%Z ->
    hold x -∗ hold key -∗ runtime w None ==∗
    ∃ n : length_value maximum, ⌜length_Z n = discard_count w x key⌝ ∗
      hold x ∗ hold key ∗ runtime (discarded w x key) None.
  Proof.
    iIntros (Hgood Hbound) "Hx Hk Hw".
    destruct (discard_measure maximum common target negative exc w x key Hgood Hbound)
      as [Hview [n [Hn Hexact]]].
    iMod (perform_keyed γ η κ ζ δ target exc (allowed (key_call m DiscardKey))
      (action (key_call m DiscardKey)) discard_size x key w _ _
      (conj Hgood Hview) Hexact realize_discard_size
      with "[] Hx Hk Hw") as (reply ->) "H".
    - iApply discard_size_correct.
    - iModIntro. iExists n. by iFrame.
  Qed.
End Measure.
