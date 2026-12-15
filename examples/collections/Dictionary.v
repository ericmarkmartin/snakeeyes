From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length ContainerSize
  TemporarySize Collections PopulateSet DictTransfer DictInsertion.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Stack Branch Reference Size ContainerSize Collections
  TemporaryInt TemporarySize.
From SnakeEyes.Examples.Collections Require Import Code Proof.

Section Results.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable factory : collection_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable source owned : loc -> O -> iProp Σ.
  Local Notation input p src := (live_argument source p (Some src)).
  Local Notation new frozen := (set_new_spec factory runtime source owned frozen).
  Local Notation first frozen src := (set_call factory frozen (Some src)).

  Lemma wp_constructed (frozen : bool) client make p src w result after :
    effect_at (first frozen src) w result after ->
    fntbl_entry client ((if frozen then impl_client_frozen_new else impl_client_set_new) make) -∗
    new frozen make -∗ input p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, input p src ∗ new_ref_result runtime owned result after v }}.
  Proof.
    iIntros (Hexact) "Hfn Hmake Hp Hw".
    iPoseProof (wp_set_new_client factory runtime source owned frozen client make p
      (Some src) w with "Hfn Hmake Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out last Hstep) "H". by apply Hexact in Hstep as [-> ->].
  Qed.

  (* On failure neither PySet_Size nor Py_DecRef needs a binding. The
     constructor has already released its own partial result. *)
  Lemma wp_skip_measure frozen client make read drop p src w e after :
    effect_at (first frozen src) w (Raised e) after ->
    fntbl_entry client (set_size_client frozen make read drop) -∗
    new frozen make -∗ input p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      input p src ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hexact) "Hfn #Hmake Hp Hw".
    have Hcode : set_size_client frozen make read drop = measure_temporary make read drop
      by destruct frozen.
    iEval (rewrite Hcode) in "Hfn". iApply (wp_measure_temporary with "Hfn").
    iPoseProof ("Hmake" $! p (Some src) w with "Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
    iDestruct "H" as (out last Hstep) "H".
    apply Hexact in Hstep as [-> ->]. iDestruct "H" as "[%Hnull Hw]".
    iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
    iLeft. by iFrame.
  Qed.

  Variable view : container_view W O (max_int ssize_t).
  Variable receiver : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Lemma wp_constructed_count frozen client make read drop p src w x mid n after :
    effect_at (first frozen src) w (Returned x) mid ->
    view SetEntries mid x = Some n ->
    (forall last, release x None mid last <-> last = after) ->
    fntbl_entry client (set_size_client frozen make read drop) -∗
    new frozen make -∗ container_size_spec view runtime receiver SetEntries read -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    input p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (length_Z n)⌝ ∗
      input p src ∗ runtime after None }}.
  Proof.
    iIntros (Hnew Hsize Hrelease) "Hfn Hmake Hsize Hdrop Hloan Hp Hw".
    destruct (measured_at view SetEntries release _ _ _ _ _ _ Hnew Hsize Hrelease)
      as [Hvalid Hexact].
    iPoseProof (wp_set_new_size_client factory runtime source owned receiver view release
      frozen client make read drop p (Some src) w Hvalid
      with "Hfn Hmake Hsize Hdrop Hloan Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "H". iDestruct "H" as (last Hstep) "[$ Hw]".
    apply Hexact in Hstep as [-> ->]. by iFrame.
  Qed.
End Results.

Section Dictionary.
  Context `{!refinedcG Σ} {W O H E : Type}.
  Variable m : insertion_model W O H E.
  Variable base : collection_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable source owned : loc -> O -> iProp Σ.
  Local Notation model := (dictionary_factory m base).
  Local Notation input p src := (live_argument source p (Some src)).
  Local Notation copy := (transfer (DictInsertion.dictionary m) (put_key m)).
  Local Notation valid mid src := (exact_dict base mid src = true /\ supports m mid src).

  Lemma wp_copy_keys (frozen : bool) client make p src w x mid ready done after :
    effect_at (allocate m frozen) w (Returned x) mid -> valid mid src ->
    effect_at (ensure m x src) mid (Returned tt) ready ->
    effect_at (copy x src) ready (Returned tt) done ->
    (forall last, sealed (population m) base frozen x done last <-> last = after) ->
    fntbl_entry client ((if frozen then impl_client_frozen_new else impl_client_set_new) make) -∗
    set_new_spec model runtime source owned frozen make -∗ input p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, input p src ∗
      optional_ref owned (Some x) v ∗ runtime after None }}.
  Proof.
    intros Halloc Hdict Hensure Hcopy Hseal.
    exact (wp_constructed model runtime source owned frozen client make p src w (Returned x) after
      (completed m base _ _ _ _ _ _ _ _ Halloc Hdict Hensure Hcopy Hseal)).
  Qed.

  Lemma wp_failed_insert frozen client make read drop p src w x mid ready e failed after :
    effect_at (allocate m frozen) w (Returned x) mid -> valid mid src ->
    effect_at (ensure m x src) mid (Returned tt) ready ->
    effect_at (copy x src) ready (Raised e) failed ->
    (forall last, release m x (Some e) failed last <-> last = after) ->
    fntbl_entry client (set_size_client frozen make read drop) -∗
    set_new_spec model runtime source owned frozen make -∗ input p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      input p src ∗ runtime after (Some e) }}.
  Proof.
    intros Halloc Hdict Hensure Hcopy Hdrop.
    exact (wp_skip_measure model runtime source owned frozen client make read drop p src w e after
      (insertion_failed m base _ _ _ _ _ _ _ _ _ Halloc Hdict Hensure Hcopy Hdrop)).
  Qed.
End Dictionary.
