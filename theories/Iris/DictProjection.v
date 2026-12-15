From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed SequenceStorage DictWalk DictStorage
  Collections ContainerAllocation ContainerPlan DictFactory.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage DictStorage Realization
  GraphHandles DictionaryCount ContainerAllocation ContainerPlan Collections.
From SnakeEyes.Runtime Require Import PlannedShapes ProjectedList DictProjection.
From SnakeEyes.Iris Require Import CollectionCall DictionaryDispatch.

Section Implementation.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable p : pool Id.
  Variable invoke : method Id.
  Variable what : projection.
  Local Notation failed := (memory_error (factory p)).
  Local Notation receiver := (graph_handle γ).
  Local Notation world := (runtime γ η κ δ failed).
  Local Notation current := (count γ η κ δ failed).
  Local Notation m := (model p invoke).
  Local Notation direct := (Project Dict what).
  Local Notation dynamic := (Project Mapping what).
  Local Notation exact := (DictFactory.exact (factory p)).

  Definition storage_entry := entry γ η κ δ failed (request p what).

  Lemma realize_storage : realizable storage_entry.
  Proof. apply realize_entry. Qed.

  Lemma direct_ok : ⊢ collect_spec m world receiver direct storage_entry.
  Proof.
    iIntros "!>" (h x w _) "[-> Hx] Hw".
    iPoseProof (run_entry γ η κ δ failed (request p what) x w with "Hw") as "H".
    iApply (run_wand storage_entry with "H"). iIntros (r) "H".
    iDestruct "H" as (next Hout) "[_ Hw]". iExists next.
    iSplit; first by iPureIntro; apply storage_at. by iFrame.
  Qed.

  Variable custom : binding Σ Id (api_result Id Id).
  Definition branch (is_exact : bool) := if is_exact then storage_entry else custom.
  Definition mapping_entry := dispatch γ η κ exact branch.
  Definition method_spec :=
    collection_spec world receiver (λ w x, exact w x = false) (fallback p invoke what) custom.

  Lemma realize_mapping : realizable custom -> realizable mapping_entry.
  Proof. intros Hcustom. apply realize_dispatch. intros []; [apply realize_storage|done]. Qed.

  Lemma mapping_ok : method_spec -∗ collect_spec m world receiver dynamic mapping_entry.
  Proof.
    iIntros "#Hcustom !>" (h x w _) "[-> Hx] Hw".
    iApply (run_dispatch γ η κ δ exact branch (resources γ failed) x w None _ with "Hw").
    iIntros "Hw". destruct (exact w x) eqn:Hexact.
    - iPoseProof (run_entry γ η κ δ failed (request p what) x w with "Hw") as "H".
      iApply (run_wand storage_entry with "H"). iIntros (r) "H".
      iDestruct "H" as (next Hout) "[_ Hw]". iExists next.
      iSplit; first by iPureIntro; apply mapping_at. by iFrame.
    - iPoseProof ("Hcustom" $! x x w with "[] [Hx] Hw") as "H"; [done|by iFrame|].
      iApply (run_wand custom with "H"). iIntros (r) "H".
      iDestruct "H" as (next Hout) "H". iExists next. iFrame.
      iPureIntro. by apply method_call.
  Qed.

  (* Preserve the source permission and retain every fresh writable
     object. Only the outer list gets a caller root. *)
  Lemma snapshot_tokens x w rs q h xs jobs ls next :
    project p what (live_entries xs) = Some (vector p jobs ls) ->
    prepare w (ContainerPlan.jobs (vector p jobs ls)) = Some next ->
    dictionary_fact γ κ x q h xs -∗ current w rs None ==∗
    dictionary_fact γ κ x q h xs ∗ shapes γ η κ jobs ∗
    published γ η (output p) 1 (SequenceHeader (list_class p) ∅ []) ListPayload ls ∗
    root γ (output p) ∗ current next (rs ⊎ {[+ output p +]}) None.
  Proof.
    iIntros (Hproject Hplan) "Hd Hw".
    iAssert ⌜dictionaries w !! x = Some (h,xs)⌝%I as %Hlookup.
    { iEval (rewrite /count storage) in "Hw". iDestruct "Hw" as "[Hs _]".
      by iApply (dictionary_lookup with "Hs Hd"). }
    have Hdesc : request p what w x = Some (vector p jobs ls).
    { by rewrite /request /stored_entries /stored_cells Hlookup. }
    iMod (success γ η κ δ failed (request p what) x w rs _ _ Hdesc Hplan
      with "Hw") as "(Hfacts & Hr & Hw)".
    iModIntro. iFrame "Hd Hr Hw". by rewrite /shapes /ContainerPlan.jobs big_sepL_app /= right_id.
  Qed.
End Implementation.

Section Overrides.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable p : pool Id.
  Variable select : projection -> Id -> list Id.
  Variable what : projection.
  Local Notation failed := (memory_error (factory p)).
  Local Notation custom := (list_method p select).
  Local Notation world := (runtime γ η κ δ failed).
  Local Notation receiver := (graph_handle γ).
  Definition override := entry γ η κ δ failed (method_plan p select what).
  Definition effective := mapping_entry γ η κ δ p what override.

  Lemma override_ok : ⊢ method_spec γ η κ δ p custom what override.
  Proof.
    iIntros "!>" (h x w _) "[-> Hx] Hw".
    iPoseProof (run_entry γ η κ δ failed (method_plan p select what) x w with "Hw") as "H".
    iApply (run_wand override with "H"). iIntros (r) "H".
    iDestruct "H" as (next Hout) "[_ Hw]". iExists next.
    iSplit; first by iPureIntro; apply list_shape. by iFrame.
  Qed.

  Lemma realize_effective : realizable effective.
  Proof. apply realize_mapping, realize_entry. Qed.

  Lemma effective_ok :
    ⊢ collect_spec (model p custom) world receiver (Project Mapping what) effective.
  Proof. iApply (mapping_ok with "[]"). iApply override_ok. Qed.
End Overrides.
