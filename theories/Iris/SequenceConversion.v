From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed Collections SequenceStorage
  DictStorage ContainerAllocation ContainerPlan DictFactory ProjectedList DictProjection
  SequenceSnapshot SequenceConversion.
From SnakeEyes.Iris Require Import Contract Argument CollectionCall Collections Ownership
  SequenceStorage DictStorage Realization RealizeEffects RealizeOwned GraphHandles
  DictionaryState DictionaryCount DictionaryDispatch ContainerPlan ObjectCall.
From SnakeEyes.Iris Require Import SequenceSnapshot.
Section Implementation.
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
  Variable emit : Id -> list Id.
  Variable methods : method Id.
  Local Notation invoke := (finite p emit).
  Local Notation m := (model p methods invoke).
  Local Notation lift := (owned_binding (E:=Id) denote receiver).

  Definition capture kind :=
    publish γ η κ δ failed (batch p emit kind).
  Definition convert := entry γ η κ δ p capture.

  Lemma realize_capture kind : realizable (capture kind).
  Proof. unfold capture. exact (ContainerPlan.realize_publish γ η κ δ failed (batch p emit kind)). Qed.

  Lemma capture_ok c : ⊢ iterator_spec γ η κ δ p capture c invoke.
  Proof.
    iIntros "!>" (kind x w _) "Hx Hw".
    iPoseProof (run_entry γ η κ δ failed (batch p emit kind) x w with "Hw") as "H".
    iApply (run_wand (lift (capture kind)) with "H"). iIntros (r) "H".
    iDestruct "H" as (last Hstep) "[_ Hw]". iExists last. iFrame.
    by iPureIntro; apply finite_result.
  Qed.

  Lemma convert_ok c :
    ⊢ collect_spec m world receiver (operation c) (convert c).
  Proof.
    iApply (entry_ok γ η κ δ p capture c methods invoke). iApply capture_ok.
  Qed.

  Lemma realize_conversion c : realizable (convert c).
  Proof. exact (realize_entry γ η κ δ p capture c realize_capture). Qed.

  Lemma perform c x w out next :
    allowed m (operation c) w x ->
    effect_at (collect_call m (operation c) x) w out next ->
    root γ x -∗ world w None ==∗
    ∃ v, result_reference denote receiver out v ∗ root γ x ∗ world next (pending out).
  Proof.
    iIntros (Hvalid Hactual) "Hx Hw".
    iPoseProof (convert_ok c) as "#Hconvert".
    iPoseProof ("Hconvert" $! x x w with "[] [Hx] Hw") as "H"; [done|by iFrame|].
    iMod (realize_result γ η κ δ p capture c x _ realize_capture with "H")
      as (r v) "[Hr H]".
    iDestruct "H" as (last Hstep) "[[_ Hx] Hw]".
    apply Hactual in Hstep as [-> ->]. iModIntro. iExists v. by iFrame.
  Qed.

  Lemma perform_returned c x w y next :
    allowed m (operation c) w x ->
    effect_at (collect_call m (operation c) x) w (Returned y) next ->
    root γ x -∗ world w None ==∗ root γ y ∗ root γ x ∗ world next None.
  Proof.
    iIntros (Hvalid Hstep) "Hx Hw".
    iMod (perform c x w _ _ Hvalid Hstep with "Hx Hw") as (v) "(Hr & Hx & Hw)".
    iDestruct "Hr" as (h _) "[_ Hr]". iModIntro. by iFrame.
  Qed.
End Implementation.
