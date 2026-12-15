From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number Length ContainerSize TemporarySize
  Collections SetStorage SetFactory SetCount SetFold TupleSnapshot TupleSet TupleSetCount.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Reference Stack Size ContainerSize Collections TemporarySize.
From SnakeEyes.Examples.Collections Require Import Code Proof.

Section Tuple.
  Context `{!refinedcG Σ, Countable Id} {limit : Z}.
  Variable common : hash_value limit.
  Variable classes : set_classes Id.
  Variable target memory_error tuple_class : Id.
  Local Notation state := (set_world Id).
  Variable base : collection_model state Id Id.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver owned payload_receiver : loc -> Id -> iProp Σ.
  Local Notation model := (tuple_factory common classes target memory_error tuple_class base).
  Local Notation maximum := (max_int ssize_t).
  Local Notation view := (sizes maximum (Id := Id)).
  Local Notation new frozen := (set_new_spec model runtime receiver owned frozen).
  Local Notation result w frozen xs := (built common target classes w frozen xs).
  Local Notation source w src := (source_items tuple_class (Runtime.SetFactory.heap w) src).
  Implicit Types (w after : state) (src : option Id) (frozen : bool) (xs : list Id).

  Lemma wp_collect_source frozen client make p src w xs :
    source w src = Some xs -> prepared classes target w ->
    fntbl_entry client ((if frozen then impl_client_frozen_new else impl_client_set_new) make) -∗
    new frozen make -∗ live_argument receiver p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, live_argument receiver p src ∗
      optional_ref owned (Some target) v ∗ runtime (result w frozen xs) None }}.
  Proof.
    iIntros (Hsource Hgiven) "Hfn Hmake Hp Hw".
    iPoseProof (wp_set_new_client model runtime receiver owned frozen client make p src w
      with "Hfn Hmake Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "H".
    apply (direct_at _ _ _ _ _ _ _ _ _ _ Hsource Hgiven) in Hstep as [-> ->]. done.
  Qed.

  Lemma wp_collect_exhausted frozen client make p src w xs :
    source w src = Some xs -> ~ Runtime.SetFactory.fresh target w ->
    fntbl_entry client ((if frozen then impl_client_frozen_new else impl_client_set_new) make) -∗
    new frozen make -∗ live_argument receiver p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, live_argument receiver p src ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime w (Some memory_error) }}.
  Proof.
    iIntros (Hsource Hused) "Hfn Hmake Hp Hw".
    iPoseProof (wp_set_new_client model runtime receiver owned frozen client make p src w
      with "Hfn Hmake Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "H".
    apply (direct_exhausted _ _ _ _ _ _ _ _ _ _ Hsource Hused) in Hstep as [-> ->]. done.
  Qed.

  Variable release : Id -> option Id -> state -> state -> Prop.
  Local Notation read := (container_size_spec view runtime payload_receiver SetEntries).
  Local Notation loan := (object_loan payload_receiver owned wp_if_precond).
  Local Notation distinct xs := (Z.of_nat (length (remove_dups xs))).

  Lemma wp_collect_size frozen client make size drop p src w xs after :
    source w src = Some xs -> Z.of_nat (length xs) <= maximum -> prepared classes target w ->
    (forall last, release target None (result w frozen xs) last <-> last = after) ->
    fntbl_entry client (set_size_client frozen make size drop) -∗
    new frozen make -∗ read size -∗ decref_spec runtime owned release drop -∗ loan -∗
    live_argument receiver p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (distinct xs)⌝ ∗
      live_argument receiver p src ∗ runtime after None }}.
  Proof.
    iIntros (Hsource Hbound Hgiven Hrelease) "Hfn Hmake Hread Hdrop Hloan Hp Hw".
    destruct (tuple_measure common classes target memory_error tuple_class base maximum release
      w frozen src xs after Hsource Hbound Hgiven Hrelease) as [Hview [n [Hn Hexact]]].
    iPoseProof (wp_set_new_size_client model runtime receiver owned payload_receiver view release
      frozen client make size drop p src w Hview
      with "Hfn Hmake Hread Hdrop Hloan Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "H". iDestruct "H" as (last Hstep) "[$ Hw]".
    apply Hexact in Hstep as [-> ->]. iFrame. by rewrite -Hn.
  Qed.
End Tuple.
