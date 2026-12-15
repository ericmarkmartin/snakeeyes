From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram
  IteratorAcquisition ListConversion ConversionProgram.
From SnakeEyes.Iris Require Import Contract Effects Methods RootedOperation ExceptionFilter
  LengthConversion IteratorAcquisition Ownership GraphTransition RootExchange StorageRead
  Realization.
From SnakeEyes.Iris Require Import ExchangeOperation ListConversion.

(* The outer operations are executable functions on a reserved graph.
   The list worker is a separate service so it can be implemented by
   a sequence of proofs about allocations, calls and slot transfers. *)
Section Conversion.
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
  Definition list_service := rooted_operation runtime hold (list_from m) worker.

  Definition entries := Entries (invoke γ pool η kept (open_input p))
    (test γ pool η kept (catches p)) worker (drop γ pool η kept (dispose p)).

  Lemma implementation :
    list_service -∗ services m runtime hold entries.
  Proof.
    iIntros "#Hworker". iSplit; first iApply invoke_ok.
    iSplit; first iApply test_ok. iSplit; first done. iApply drop_ok.
  Qed.

  Lemma realize :
    (forall x, live pool x) -> realizable worker -> implemented entries.
  Proof.
    intros Hlive Hworker. split; first by apply realize_invoke.
    split; first apply realize_test. split; first done. by apply realize_drop.
  Qed.

  Variable explain : diagnostic W Id Id.
  Variable carried : iProp Σ.
  Definition entry mode := ListConversion.entry entries (replace γ pool η kept explain) mode.

  Lemma run mode x w :
    list_service -∗ carried -∗ hold x -∗ runtime w None -∗
    run_effect runtime (entry mode) x (convert m (diagnosis explain) mode x) w
      (λ out _, carried ∗ remaining hold mode x ∗ success_refs hold out).
  Proof.
    iIntros "#Hworker HP Hx Hw".
    iApply (run_conversion m runtime hold entries (diagnosis explain) carried
      (replace γ pool η kept explain) mode x w with "[] [] HP Hx Hw").
    - by iApply (implementation with "Hworker").
    - iApply replace_ok.
  Qed.

  Lemma execute mode x w :
    let answer := ConversionProgram.run p explain mode x w in
    (forall y, live pool y) -> realizable worker ->
    list_service -∗ carried -∗ hold x -∗ runtime w None ==∗
      carried ∗ remaining hold mode x ∗ success_refs hold answer.1 ∗
      runtime answer.2 (pending answer.1).
  Proof.
    intros answer Hlive Hworker.
    have Hentry : realizable (entry mode).
    { exact (ListConversion.realize entries (replace γ pool η kept explain) mode
        (realize Hlive Hworker) (realize_replace γ pool η kept Hlive explain)). }
    iIntros "#Hworker HP Hx Hw".
    iPoseProof (run mode x w with "Hworker HP Hx Hw") as "H".
    iMod (Hentry x _ with "H") as (out) "H".
    iDestruct "H" as (after Hrun) "[(HP & Hx & Hout) Hw]".
    apply (run_ok p explain mode x w) in Hrun as [-> ->]. by iFrame.
  Qed.
End Conversion.
