From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Indexed Collections SequenceStorage
  DictStorage ContainerAllocation ContainerPlan DictFactory ProjectedList DictProjection
  SequenceSnapshot SequenceConversion LengthHint SequenceIterator.
From SnakeEyes.Iris Require Import Contract Argument Effects CollectionCall Collections Ownership
  SequenceStorage DictStorage Realization RealizeEffects RealizeOwned GraphHandles
  DictionaryState DictionaryCount DictionaryDispatch ContainerPlan ObjectCall
  RootedOperation Publication SequenceSnapshot.

(* Clients may use a model that overrides a chosen iterable branch of
   an existing collection model. A successful worker must still return
   the required exact container in the world after releasing the iterator. *)
Section Selected.
  Context {Σ : gFunctors} {W O M E : Type} {maximum : Z}.
  Variable m : sequence_iterator W O M E maximum.
  Variable base : collection_model W O E.
  Variable use : W -> O -> bool.
  Variable world : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable kind : array_kind.
  Local Notation slow := (collect_iterator m kind).
  Local Notation loan := (logical_handle hold).
  Local Notation call := (collect_call (SequenceIterator.model m base use) (sequence_op kind)).
  Local Notation lift := (owned_binding (E:=E) (@eq (option O)) loan).
  Variable worker : binding Σ O (api_result O E).

  Lemma publish_selected src w :
    routed base use kind w src ->
    (∀ y after, slow src w (Returned y) after -> exact_array base kind after y = true) ->
    rooted_operation world hold slow worker -∗
    loan src src -∗ world w None -∗
    run (lift (publish_binding worker publish_logical)) src (unary_post world loan call src src w).
  Proof.
    iIntros (Hroute Hshape) "#Hworker Hsrc Hw".
    iPoseProof (publish_rooted world hold _ loan publish_logical slow worker
      with "[] Hworker") as "#Hentry"; first iApply logical_publication.
    iApply (run_wand (lift (publish_binding worker publish_logical)) with "(Hentry Hsrc Hw)").
    iIntros (r) "H". iDestruct "H" as (last Hrun) "[Hsrc Hw]".
    iExists last. iFrame. iPureIntro. apply (selected m base use _ _ _ _ _ Hroute).
    split; first done. destruct r; [by apply Hshape|done].
  Qed.
End Selected.

(* The graph-backed fast paths can dispatch to the very same protocol.
   This adapter supplies the owned logical handle expected by the existing
   snapshot binding, preserving its precise result-shape check. *)
Section Graph.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Context {M : Type} {maximum : Z}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable p : arena Id.
  Variable c : conversion.
  Variable m : sequence_iterator (dictionary_world Id) Id M Id maximum.
  Variable worker : array_kind -> binding Σ Id (api_result Id Id).
  Local Notation world := (runtime γ η κ δ (memory_error (factory (layout p)))).
  Local Notation loan := (graph_handle γ).
  Local Notation lift := (owned_binding (E:=Id) (@eq (option Id)) loan).
  Local Notation slow := (collect_iterator m).
  Definition publish kind := publish_binding (worker kind) publish_logical.

  Definition shaped := ∀ kind src w y after,
    select p c w src = Iterate kind ->
    slow kind src w (Returned y) after -> exact_array_at (layout p) kind after y = true.

  Lemma link_iterator :
    shaped ->
    (□ ∀ kind, rooted_operation world (root γ) (slow kind) (worker kind)) -∗
    iterator_spec γ η κ δ p publish c slow.
  Proof.
    intros Hshape. iIntros "#Hworker !>" (kind src w Hroute) "Hsrc Hw".
    iPoseProof (publish_rooted world (root γ) _ loan publish_logical (slow kind)
      (worker kind) with "[] Hworker") as "#Hentry"; first iApply logical_publication.
    iApply (run_wand (lift (publish kind)) with "(Hentry Hsrc Hw)").
    iIntros (r) "H". iDestruct "H" as (last Hrun) "[Hsrc Hw]".
    iExists last. iFrame. iPureIntro. split; first done.
    destruct r; [exact (Hshape _ _ _ _ _ Hroute Hrun)|done].
  Qed.

  Lemma link methods :
    shaped ->
    (□ ∀ kind, rooted_operation world (root γ) (slow kind) (worker kind)) -∗
    collect_spec (SequenceConversion.model p methods slow) world loan (operation c)
      (entry γ η κ δ p publish c).
  Proof.
    iIntros (Hshape) "#Hworker".
    iApply entry_ok. by iApply (link_iterator Hshape with "Hworker").
  Qed.

  Lemma realize_publish :
    (∀ kind, realizable (worker kind)) -> realizable (entry γ η κ δ p publish c).
  Proof.
    intros Hworkers. apply realize_entry. intros kind. apply realize_publication.
    - exact (Hworkers kind).
    - iIntros ([y|e] Φ) "H"; [by iExists (Some y)|by iExists None].
  Qed.
End Graph.
