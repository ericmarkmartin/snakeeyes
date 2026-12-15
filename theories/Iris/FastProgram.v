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

Section Fast.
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
  Variable base : sequence_ops W Id Id.
  Variable detail : fast_diagnostic W Id.
  Local Notation context := (fast_base base detail).
  Local Notation ops := (fast_model p base detail).
  Local Notation test := (RootedTest.inspect runtime (fast_input base)).
  Local Notation pin := (ExchangeOperation.invoke γ pool η kept (λ x, ret x)).
  Local Notation report msg := (ExchangeOperation.replace γ pool η kept (λ _, detail msg)).

  Definition message (q msg : list Z) : iProp Σ := ⌜q = msg⌝.
  Definition entry := FastInput.published hold impl test pin (λ msg, report msg).
  Definition raw := FastInput.raw impl test pin (λ msg, report msg).

  Lemma pin_ok : ⊢ retain_spec context runtime hold pin.
  Proof.
    iIntros "!>" (x w _) "Hx Hw".
    iPoseProof (invoke_ok γ pool η kept (λ x, ret x)) as "#Hcall".
    iApply (run_wand pin with "(Hcall Hx Hw)"). iIntros (out) "H".
    iDestruct "H" as (after [-> ->]) "([Hx Hdup] & Hw)". by iFrame.
  Qed.

  Lemma implementation :
    shaped p (exact base ListPayload) ->
    service -∗ fast_spec runtime loan ops message entry.
  Proof.
    iIntros (Hshape) "#Hworker".
    have Hresult : FastInput.shape m context.
    { intros x msg w y after _ Hrun. exact (ConversionProgram.result_shape p
        (λ _, detail msg) _ BorrowInput x w y after Hshape Hrun). }
    iApply (FastInput.implementation m context runtime hold message impl test pin
      (λ msg, report msg) Hresult with "[]").
    iSplit; first iApply inspect_ok. iSplit; first iApply pin_ok. iSplit.
    - by iApply (ConversionProgram.implementation γ pool η kept p worker with "Hworker").
    - iIntros "!>" (q msg). iIntros "!>" (x e w Htype) "-> Hx Hw".
      iPoseProof (replace_ok γ pool η kept (catches p) (λ _, detail msg) (message msg msg))
        as "#H". iApply ("H" with "[//] [] Hx Hw"). done.
  Qed.

  Hypothesis Hlive : forall x, live pool x.
  Hypothesis Hworker : realizable worker.

  Lemma realize : realizable raw.
  Proof.
    apply FastInput.realize_raw. split; first apply realize_inspect.
    split; first exact (realize_invoke γ pool η kept Hlive (λ x, ret x)).
    split; first exact (ConversionProgram.realize γ pool η kept p worker Hlive Hworker).
    intros msg. exact (realize_replace γ pool η kept Hlive (λ _, detail msg)).
  Qed.

  Lemma execute x msg w :
    let reply := fast_run p base detail x msg w in
    shaped p (exact base ListPayload) ->
    service -∗ hold x -∗ runtime w None ==∗
      hold x ∗ success_refs hold reply.1 ∗ runtime reply.2 (pending reply.1).
  Proof.
    intros reply Hshape. iIntros "#Hworker Hx Hw".
    iPoseProof (implementation Hshape with "Hworker") as "#Hentry".
    iPoseProof ("Hentry" $! x msg x msg w with "[] [Hx] [] Hw") as "H";
      [done|by iFrame|done|].
    iMod (run_owned _ _ raw (x,msg) _ realize with "H") as (r v) "[Href Hpost]".
    iDestruct "Hpost" as (after Hrun) "[[[_ Hx] _] Hw]".
    apply (fast_ok p base detail x msg Hshape w) in Hrun as [-> ->].
    iModIntro. iFrame "Hx Hw". subst reply. destruct (fast_run p base detail x msg w).1 as [y|e]; last done.
    by iDestruct "Href" as (h _) "[_ $]".
  Qed.
End Fast.
