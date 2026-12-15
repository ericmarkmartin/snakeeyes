From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Indexed Collections SequenceStorage
  DictStorage ContainerAllocation ContainerPlan DictFactory ProjectedList DictProjection
  ListConversion MappingOutput.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles DictStorage SequenceStorage
  ContainerPlan RootedOperation Realization Publication Collections DictProjection
  IteratorAcquisition ListConversion RootedTest MappingOutput.

(* Dictionary storage still handles exact dictionaries. Non-exact
   receivers run the method, test its actual result, then convert only
   when necessary. The method and iterator implementations may reenter. *)
Section Projection.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable pool : pool Id.
  Local Notation world := (runtime γ η κ δ (memory_error (factory pool))).
  Local Notation loan := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation state := (dictionary_world Id).
  Local Notation plain := (exact_array_at pool ListPayload).
  Local Notation builtin := (DictFactory.exact (factory pool)).
  Variable p : list_conversion state Id Id.
  Variable methods : mapping_methods state Id Id.
  Variable what : projection.
  Variable impl : conversion_entries Σ Id Id.
  Variable call : binding Σ Id (api_result Id Id).
  Variable replace : Id -> binding Σ (Id * Id) Id.
  Local Notation action := (invoke p methods plain).
  Local Notation test := (RootedTest.inspect world plain).
  Local Notation custom := (published hold impl call test replace).
  Local Notation ops := (operations p methods plain world hold what impl call test replace).
  Definition entry := mapping_entry γ η κ δ pool what custom.

  Definition shape :=
    forall x w raw mid y after,
      builtin w x = false -> call_method methods what x w (Returned raw) mid ->
      plain mid raw = false ->
      convert p (explain_method methods what x) ConsumeInput raw mid (Returned y) after ->
      plain after y = true.

  Lemma method_ok :
    shape -> ops -∗ method_spec γ η κ δ pool action what custom.
  Proof.
    intros Hshape. iIntros "#Hops !>" (h x w Hother) "Hx Hw".
    iPoseProof (MappingOutput.publish p methods plain world hold what impl call test replace
      with "Hops") as "#Hmethod".
    iApply (run_wand custom with "(Hmethod Hx Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hrun) "[Hx Hw]". iExists after. iFrame.
    iPureIntro. split; first done. destruct out as [y|e]; last done.
    eapply output_exact; [|exact Hrun].
    intros raw mid Hcall Hraw Hconvert. exact (Hshape _ _ _ _ _ _ Hother Hcall Hraw Hconvert).
  Qed.

  Lemma implementation :
    shape ->
    rooted_operation world hold (call_method methods what) call -∗
    services p world hold impl -∗
    (□ ∀ x, explanation_spec world hold (is_type_error p)
      (explain_method methods what x) (hold x) (replace x)) -∗
    collect_spec (DictProjection.model pool action) world loan (Project Mapping what) entry.
  Proof.
    iIntros (Hshape) "#Hcall #Hservice #Hreplace".
    iApply (mapping_ok with "[]"). iApply (method_ok Hshape with "[]").
    iFrame "#". iApply inspect_ok.
  Qed.

  Lemma realize :
    realizable call -> ListConversion.implemented impl ->
    (forall x, realizable (replace x)) -> realizable entry.
  Proof.
    intros Hcall Himpl Hreplace. apply realize_mapping.
    apply realize_published. split; first done. split; first apply realize_inspect. done.
  Qed.
End Projection.
