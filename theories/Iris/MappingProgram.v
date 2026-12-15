From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram
  IteratorAcquisition ListConversion ConversionProgram.
From SnakeEyes.Iris Require Import Contract Effects Methods RootedOperation ExceptionFilter
  LengthConversion IteratorAcquisition Ownership GraphTransition RootExchange StorageRead
  Realization.
From SnakeEyes.Runtime Require Import Indexed Collections Sequence MappingOutput FastInput
  ConversionDispatch.
From SnakeEyes.Iris Require Import ObjectCall Publication RealizeOwned RootedTest
  ExchangeOperation CollectionCall Collections Sequence ListConversion MappingOutput
  FastInput ConversionProgram.

Section Methods.
  Context `{Countable Id, !objectsG Σ Id} {W : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable kept : W -> list Id.
  Local Notation runtime := (account γ pool η kept).
  Local Notation hold := (root γ).
  Variable p : conversion_program W Id Id.
  Variable worker : binding Σ Id (api_result Id Id).
  Local Notation m := (ConversionProgram.model p).
  Local Notation loan := (logical_handle hold).
  Local Notation impl := (ConversionProgram.entries γ pool η kept p worker).
  Local Notation service := (list_service γ pool η kept p worker).
  Variable methods : method_program W Id Id.
  Variable base : collection_model W Id Id.
  Variable what : projection.
  Local Notation policy := (callbacks methods).
  Local Notation profile := (mapping_model p methods base).
  Local Notation op := (Project Mapping what).
  Local Notation plain := (exact_array base ListPayload).
  Local Notation inspect := (RootedTest.inspect runtime plain).
  Local Notation call := (ExchangeOperation.invoke γ pool η kept (lookup_call methods what)).
  Local Notation diagnose x := (report_method methods what x).
  Local Notation report x := (ExchangeOperation.replace γ pool η kept (diagnose x)).
  Local Notation direct := (exact_dict base).
  Local Notation action := (collect_call profile op).

  Definition entry := MappingOutput.published hold impl call inspect (λ x, report x).
  Definition raw := MappingOutput.raw_entry impl call inspect (λ x, report x).
  Definition method_spec := collection_spec runtime loan (λ w x, direct w x = false) action entry.

  Lemma implementation : shaped p plain -> service -∗ method_spec.
  Proof.
    intros Hshape. iIntros "#Hworker !>" (h x w Hother) "Hx Hw".
    iPoseProof (MappingOutput.publish m policy plain runtime hold what impl call inspect
      (λ x, report x) with "[]") as "#Hmethod".
    { iSplit; first iApply invoke_ok. iSplit; first iApply inspect_ok. iSplit.
      - by iApply (ConversionProgram.implementation γ pool η kept p worker with "Hworker").
      - iIntros "!>" (receiver). iApply (replace_ok γ pool η kept (catches p)
          (diagnose receiver) (hold receiver)). }
    iApply (run_wand entry with "(Hmethod Hx Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hrun) "[Hx Hw]". iExists after. iFrame.
    iPureIntro. apply (overridden m policy base what x w out after Hother).
    split; first done. destruct out as [y|e]; last done.
    exact (method_shape p methods plain what x w y after Hshape Hrun).
  Qed.

  (* An exact dictionary can delegate to a separate built-in projection.
     The method service has no obligations on that branch. *)
  Definition combine (storage : binding Σ Id (api_result Id Id)) :=
    branch (RootedTest.inspect runtime direct) storage entry.

  Lemma dispatch storage :
    shaped p plain -> service -∗
    collection_spec runtime loan (λ w x, direct w x = true)
      (collect_call base op) storage -∗
    collect_spec profile runtime loan op (combine storage).
  Proof.
    intros Hshape. iIntros "#Hworker #Hstorage !>" (h x w _) "[-> Hx] Hw".
    iApply (run_branch runtime hold direct _ storage entry x w _ with "[] Hx Hw");
      first iApply inspect_ok.
    iIntros "Hx Hw". destruct (direct w x) eqn:Hdirect.
    - iApply (run_wand storage with "(Hstorage [//] [Hx] Hw)"); first by iFrame.
      iIntros (out) "H". iDestruct "H" as (after Hstep) "[Hx Hw]". iExists after. iFrame.
      iPureIntro. by apply (builtin m policy base _ _ _ _ _ Hdirect).
    - iPoseProof (implementation Hshape with "Hworker") as "#H".
      iApply ("H" with "[//] [Hx] Hw"). by iFrame.
  Qed.

  Hypothesis Hlive : forall x, live pool x.
  Hypothesis Hworker : realizable worker.

  Lemma realize : realizable raw.
  Proof.
    apply MappingOutput.realize_raw.
    split; first exact (realize_invoke γ pool η kept Hlive (lookup_call methods what)).
    split; first apply realize_inspect.
    split; first exact (ConversionProgram.realize γ pool η kept p worker Hlive Hworker).
    intros x. exact (realize_replace γ pool η kept Hlive (diagnose x)).
  Qed.

  Lemma realize_combined storage : realizable storage -> realizable (combine storage).
  Proof.
    intros Hstorage. unfold combine. apply realize_branch;
      [apply realize_inspect|exact Hstorage|]. apply realize_owned. exact realize.
  Qed.

  Lemma execute x w :
    let reply := method_run p methods plain what x w in
    direct w x = false -> shaped p plain ->
    service -∗ hold x -∗ runtime w None ==∗
      hold x ∗ success_refs hold reply.1 ∗ runtime reply.2 (pending reply.1).
  Proof.
    intros reply Hother Hshape. iIntros "#Hworker Hx Hw".
    iPoseProof (implementation Hshape with "Hworker") as "#Hentry".
    iPoseProof ("Hentry" $! x x w with "[//] [Hx] Hw") as "H"; first by iFrame.
    iMod (run_owned _ _ raw x _ realize with "H") as (r v) "[Href Hpost]".
    iDestruct "Hpost" as (after Hrun) "[[_ Hx] Hw]".
    apply (mapping_at p methods base what x w Hother Hshape) in Hrun as [-> ->].
    iModIntro. iFrame "Hx Hw". subst reply.
    destruct (method_run p methods plain what x w).1 as [y|e]; last done.
    by iDestruct "Href" as (h _) "[_ $]".
  Qed.
End Methods.
