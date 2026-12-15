From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length ContainerSize TemporarySize
  Collections SetStorage SetFactory CachedSet CachedSource SetCount MergeSet MergeCount.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Stack Reference Size ContainerSize Collections TemporarySize.
From SnakeEyes.Examples.Collections Require Import Code Proof.

Section Copy.
  Context `{!refinedcG Σ, Countable Id}.
  Variable view : cache_view Id.
  Variable classes : set_classes Id.
  Variables target memory_error : Id.
  Local Notation state := (set_world Id).
  Variable base : collection_model state Id Id.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation model := (merge_factory view classes target memory_error base).
  Local Notation result w frozen xs := (copied classes target w frozen xs).
  Local Notation new frozen := (set_new_spec model runtime receiver owned frozen).
  Local Notation input p src := (live_argument receiver p (Some src)).
  Implicit Types (w after : state) (src : Id) (frozen : bool) (xs : cache Id).

  Lemma wp_copy frozen client make p src w xs :
    read view w src = Some xs -> prepared classes target w ->
    fntbl_entry client ((if frozen then impl_client_frozen_new else impl_client_set_new) make) -∗
    new frozen make -∗ input p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, input p src ∗
      optional_ref owned (Some target) v ∗ runtime (result w frozen xs) None }}.
  Proof.
    iIntros (Hread Hgiven) "Hfn Hmake Hp Hw".
    iPoseProof (wp_set_new_client model runtime receiver owned frozen client make p (Some src) w
      with "Hfn Hmake Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "H".
    by apply (merge_at _ _ _ _ _ _ _ _ _ Hread Hgiven) in Hstep as [-> ->].
  Qed.

  Lemma wp_copy_exhausted frozen client make p src w xs :
    read view w src = Some xs -> ~Runtime.SetFactory.fresh target w ->
    fntbl_entry client ((if frozen then impl_client_frozen_new else impl_client_set_new) make) -∗
    new frozen make -∗ input p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, input p src ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime w (Some memory_error) }}.
  Proof.
    iIntros (Hread Hused) "Hfn Hmake Hp Hw".
    iPoseProof (wp_set_new_client model runtime receiver owned frozen client make p (Some src) w
      with "Hfn Hmake Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "H".
    by apply (merge_exhausted _ _ _ _ _ _ _ _ _ Hread Hused) in Hstep as [-> ->].
  Qed.

  Variable payload_receiver : loc -> Id -> iProp Σ.
  Variable release : Id -> option Id -> state -> state -> Prop.
  Local Notation maximum := (max_int ssize_t).
  Local Notation size xs := (Z.of_nat (length xs)).
  Local Notation loan := (object_loan payload_receiver owned wp_if_precond).
  Local Notation sizes := (sizes maximum (Id := Id)).

  Lemma wp_copy_size frozen client make measure drop p src w xs after :
    read view w src = Some xs -> size xs <= maximum -> prepared classes target w ->
    (forall last, release target None (result w frozen xs) last <-> last = after) ->
    fntbl_entry client (set_size_client frozen make measure drop) -∗
    new frozen make -∗ container_size_spec sizes runtime payload_receiver SetEntries measure -∗
    decref_spec runtime owned release drop -∗ loan -∗ input p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (size xs)⌝ ∗
      input p src ∗ runtime after None }}.
  Proof.
    iIntros (Hread Hbound Hgiven Hrelease) "Hfn Hmake Hmeasure Hdrop Hloan Hp Hw".
    destruct (measure_copy view classes target memory_error base maximum release w frozen
      src xs after Hread Hbound Hgiven Hrelease) as [Hview [n [Hn Hexact]]].
    iPoseProof (wp_set_new_size_client model runtime receiver owned payload_receiver sizes release
      frozen client make measure drop p (Some src) w Hview
      with "Hfn Hmake Hmeasure Hdrop Hloan Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "H". iDestruct "H" as (last Hstep) "[$ Hw]".
    apply Hexact in Hstep as [-> ->]. iFrame. by rewrite -Hn.
  Qed.
End Copy.
