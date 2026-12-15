From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictStorage SetStorage SetFactory LinearSet LinearAdd SetFold TupleSnapshot TupleSet.
From SnakeEyes.Iris Require Import Contract Ownership RootList GraphHandles GraphIndicator
  GraphRoots Realization SequenceStorage DictStorage SetStorage SetState.
From SnakeEyes.Iris Require Import ObjectCall Collections SetFactory FactoryMeasure
  TupleSnapshot SetFold.

Section Constructor.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Context {limit : Z}.
  Variable common : hash_value limit.
  Variable target : Id.
  Local Notation state := (set_world Id).
  Implicit Types (w : state) (xs : list Id) (key : Id).
  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable classes : set_classes Id.
  Variables memory_error tuple_class : Id.
  Local Notation own := (graph_handle γ).
  Local Notation argument := (tuple_source γ tuple_class).
  Local Notation installed := (set_runtime γ η κ ζ δ target memory_error).
  Local Notation runtime := (factory_runtime γ η κ ζ classes target δ memory_error).
  Local Notation factory frozen := (make γ η κ ζ classes target δ memory_error frozen).
  Local Notation read := (snapshot γ tuple_class).
  Local Notation insert x := (fill γ η κ ζ common x).
  Local Notation source w src := (source_items tuple_class (SetFactory.heap w) src).
  Local Notation prepared w := (SetFactory.prepared classes target w).
  Local Notation created w frozen := (allocate classes target w frozen).
  Local Notation result w frozen xs := (built common target classes w frozen xs).
  Implicit Types (src : option Id) (frozen : bool) (q : Qp).

  (* The raw allocator result remains local while the tuple is read
     and each pin is consumed. Neither table class is published until
     the complete loop has returned. *)
  Definition from_tuple frozen : binding Σ (option Id) (option Id).
  Proof.
    refine {| run := λ src Φ, run (factory frozen) None (λ v, match v with
      | None => Φ None
      | Some x => run read src (λ xs, run (insert x) xs (λ _, Φ (Some x)))
      end) |}.
    iIntros (src Φ Ψ) "H Hk".
    iApply (run_wand (factory frozen) with "H"). iIntros ([x|]) "H"; last by iApply "Hk".
    iApply (run_wand read with "H"). iIntros (xs) "H".
    iApply (run_wand (insert x) with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_from_tuple frozen : realizable (from_tuple frozen).
  Proof.
    iIntros (src Φ) "H".
    iMod (realize_make γ η κ ζ classes target δ memory_error frozen None _
      with "H") as ([x|]) "H"; last by iExists None.
    iMod (realize_snapshot γ tuple_class src _ with "H") as (xs) "H".
    iMod (realize_fill γ η κ ζ common x xs _ with "H") as (_) "H". by iExists (Some x).
  Qed.

  Lemma input_readable q src w :
    runtime w None -∗ argument q src src -∗ ⌜exists xs, source w src = Some xs⌝.
  Proof.
    rewrite factory_storage.
    iDestruct 1 as (rs) "[[[[_ [Hs _]] _] _] _]".
    iIntros "Harg". by iApply (input_current with "Hs Harg").
  Qed.

  Lemma availability w :
    runtime w None -∗ ⌜prepared w \/ ~ fresh target w⌝.
  Proof.
    iIntros "[[%Hgiven _]|Hw]"; first by iPureIntro; left.
    iDestruct (installed_used with "Hw") as %Hused. by iPureIntro; right.
  Qed.

  Lemma read_installed w src xs (Φ : list Id -> iProp Σ) :
    source w src = Some xs ->
    installed w None -∗ (installed w None -∗ list_roots γ xs -∗ Φ xs) -∗ run read src Φ.
  Proof.
    iIntros (Hread) "[Hg Hextra] Hk".
    iDestruct "Hg" as (rs) "[Hs He]".
    iApply (run_snapshot γ tuple_class _ _ _ _ _ Hread with "Hs").
    iIntros "Hs Hkeys". iApply ("Hk" with "[Hs He Hextra] Hkeys").
    iFrame "Hextra". iExists _. by iFrame.
  Qed.

  Variable base : collection_model state Id Id.
  Local Notation tuple_model := (tuple_factory common classes target memory_error tuple_class base).
  Local Notation output frozen := (owned_binding (@eq (option Id)) own (from_tuple frozen)).

  Lemma from_tuple_correct q frozen :
    ⊢ set_new_spec tuple_model runtime (argument q) frozen (output frozen).
  Proof.
    iIntros "!>" (p src w) "Harg Hw".
    iDestruct (bi.sep_elim_l with "Harg") as %Hp. subst p.
    iDestruct (input_readable with "Hw Harg") as %[xs Hread].
    iDestruct (availability with "Hw") as %Havailable.
    iPoseProof (constructor_correct γ η κ ζ classes target δ memory_error base frozen) as "#Hnew".
    iPoseProof ("Hnew" $! None None w with "[] Hw") as "H"; first done.
    iApply (run_wand (factory frozen) with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (mid Hrun) "[_ Hw]".
    destruct Havailable as [Hgiven|Hused].
    - apply (create_at _ _ _ _ _ _ Hgiven) in Hrun as [-> ->].
      iDestruct (reference_exact γ (Some target) v with "Href") as "[-> Hx]".
      iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _
        (allocated_used classes target w frozen))) in "Hw".
      have Hkept := source_preserved common classes target tuple_class w frozen src xs []
        Hread (proj1 Hgiven).
      iApply (read_installed (created w frozen) src xs _ Hkept with "Hw").
      iIntros "Hw Hkeys". iApply (run_fill γ η κ ζ common target δ memory_error _ xs _
        (allocated_valid classes target w frozen common) with "Hx Hkeys Hw").
      iIntros "Hx Hw". iExists (Returned target).
      iSplitL "Hx"; first by iExists target; iFrame.
      iExists (result w frozen xs). iFrame "Harg".
      iSplit; last by iRight. iPureIntro.
      by apply (direct_at _ _ _ _ _ _ _ _ _ _ Hread Hgiven).
    - apply (exhausted_at _ _ _ _ _ _ Hused) in Hrun as [-> ->].
      iDestruct "Href" as %Hv. change (v = None) in Hv. subst v. iExists (Raised memory_error).
      iSplit; first done. iExists w. iFrame. iPureIntro.
      by apply (direct_exhausted _ _ _ _ _ _ _ _ _ _ Hread Hused).
  Qed.
End Constructor.
