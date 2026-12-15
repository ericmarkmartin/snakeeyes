From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Indexed Collections SequenceStorage
  DictStorage ContainerAllocation ContainerPlan DictFactory ProjectedList DictProjection
  SequenceSnapshot SequenceConversion.
From SnakeEyes.Iris Require Import Contract Argument CollectionCall Collections Ownership
  SequenceStorage DictStorage Realization RealizeEffects RealizeOwned GraphHandles
  DictionaryState DictionaryCount DictionaryDispatch ContainerPlan ObjectCall.

Section Snapshot.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable p : arena Id.
  Local Notation state := (dictionary_world Id).
  Local Notation failed := (memory_error (factory (layout p))).
  Local Notation receiver := (graph_handle γ).
  Local Notation denote := (@eq (option Id)).
  Local Notation world := (runtime γ η κ δ failed).
  Variable custom : array_kind -> binding Σ Id (option Id).
  Variable c : conversion.
  Local Notation test := (select p c).
  Local Notation lift := (owned_binding (E:=Id) denote receiver).

  Definition raw_branch (s : choice Id) :=
    match s with
    | Share y => reindex_binding (graph_pin γ) (λ _ : Id, Some y)
    | Construct job => publish γ η κ δ failed (proposal job)
    | Iterate kind => custom kind
    end.
  Definition raw := dispatch γ η κ test raw_branch.
  Definition entry := lift raw.

  Lemma realize_raw : (∀ kind, realizable (custom kind)) -> realizable raw.
  Proof.
    intros Hcustom. apply realize_dispatch. intros [y|job|kind].
    - apply realize_reindex, realize_pin.
    - apply realize_publish.
    - apply Hcustom.
  Qed.

  Lemma realize_entry : (∀ kind, realizable (custom kind)) -> realizable entry.
  Proof. intros Hcustom. apply realize_owned, realize_raw. done. Qed.

  Lemma realize_result x Φ :
    (∀ kind, realizable (custom kind)) ->
    run entry x Φ ==∗ ∃ out v, result_reference denote receiver out v ∗ Φ out.
  Proof.
    intros Hcustom. exact (run_owned _ _ _ _ _ (realize_raw Hcustom)).
  Qed.

  Variable methods : method Id.
  Variable invoke : iterator Id.
  Local Notation m := (model p methods invoke).
  Local Notation op := (operation c).
  Local Notation call := (collect_call m op).

  Definition iterator_spec :=
    (□ ∀ kind x w, ⌜test w x = Iterate kind⌝ -∗
      receiver x x -∗ world w None -∗
      run (lift (custom kind)) x (unary_post world receiver (callback p invoke kind) x x w))%I.

  Lemma shared x y w :
    test w x = Share y -> receiver x x -∗ world w None -∗
    run (lift (raw_branch (Share y))) x (unary_post world receiver call x x w).
  Proof.
    iIntros (Hshare) "Hx Hw". iDestruct "Hw" as (rs) "Hw".
    iDestruct "Hw" as "(Hs & He & %Hseq & Hrest)".
    iExists (heap w),rs. iFrame "Hs".
    iSplit; first by iPureIntro; apply (share_live _ _ _ _ _ Hseq Hshare).
    iIntros "Hs Hy". iExists (Returned y). iSplitL "Hy".
    - iExists y. by iFrame.
    - iExists w. iFrame "Hx". iSplit.
      + iPureIntro. by apply (share_at p methods invoke c w x y Hshare).
      + iExists (rs ⊎ {[+ y +]}). by iFrame.
  Qed.

  Lemma entry_ok : iterator_spec -∗ collect_spec m world receiver op entry.
  Proof.
    iIntros "#Hcustom !>" (h x w _) "[-> Hx] Hw".
    iApply (run_dispatch γ η κ δ test raw_branch (resources γ failed) x w None _ with "Hw").
    iIntros "Hw". destruct (test w x) as [y|job|kind] eqn:Htest.
    - iApply (shared x y w Htest with "[Hx] Hw"). by iFrame.
    - iPoseProof (run_entry γ η κ δ failed (proposal job) x w with "Hw") as "H".
      iApply (run_wand (lift (raw_branch (Construct job))) with "H"). iIntros (r) "H".
      iDestruct "H" as (last Hstep) "[_ Hw]". iExists last. iFrame.
      iSplit; last done. iPureIntro. by apply convert; rewrite /execute Htest.
    - iPoseProof ("Hcustom" $! kind x w with "[] [Hx] Hw") as "H"; [done|by iFrame|].
      iApply (run_wand (lift (custom kind)) with "H"). iIntros (r) "H".
      iDestruct "H" as (last Hstep) "[Hx Hw]". iExists last. iFrame.
      iPureIntro. by apply convert; rewrite /execute Htest.
  Qed.
End Snapshot.
