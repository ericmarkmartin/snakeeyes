From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectProgram Indexed Collections
  Sequence SequenceStorage HintExample ArrayDrainExample GraphCollection GraphCollectionAPI
  GraphCopy ListConversion FastInput ConversionProgram ConversionDispatch GraphFast.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods SequenceStorage GraphHandles
  GraphIndicator GraphCollection GraphList StorageRead Realization Argument RealizeEffects
  GraphCopy RootedOperation Sequence ExceptionFilter RootedTest LengthConversion
  IteratorAcquisition ListConversion FastInput GraphCollectionDrop ConvertIterator.

Section Fast.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Variable empty : option Id.
  Variable f : ArrayDrainExample.failure.
  Variable n : Length.length_value maximum.
  Variable refusal : Id -> obj.
  Variable matches : Id -> bool.
  Variable detail : list Z -> Id -> obj.
  Local Notation state := (queue_state Id).
  Local Notation loan := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation active := (GraphCopy.runtime cfg γ η δ ζ empty).
  Local Notation copier := (GraphCopy.worker cfg γ η δ ζ).
  Variable base : collection_model state Id Id.
  Variable ops : sequence_ops state Id Id.
  Local Notation p := (protocol cfg empty f n refusal matches base).
  Local Notation cv := (ConversionProgram.model p).
  Local Notation fb := (rules cfg detail ops).
  Local Notation profile := (GraphFast.model cfg empty f n refusal matches detail base ops).
  Local Notation result_of := (GraphFast.execute cfg empty f n refusal matches detail base ops).
  Local Notation reason := (replacement cfg detail).
  Local Notation opening := (GraphFast.opening cfg refusal).
  Implicit Types (w : state) (rs : gmultiset Id) (x y : Id) (msg : list Z).

  Definition message (q : list Z) msg : iProp Σ := ⌜q = msg⌝.
  Definition test := storage_read active (λ _ e, Some (matches e)).
  Definition inspect := RootedTest.inspect active (fast_input fb).
  Definition retain := reindex_binding copier (@RetainResult Id).
  Definition get := reindex_binding copier opening.
  Definition fill := ConvertIterator.invoke cfg γ η δ ζ empty f n refusal ListPayload base.
  Definition drop := reindex_binding (graph_drop γ) (@Some Id).
  Definition entries := Entries get test fill drop.

  Definition replace msg : binding Σ (Id * Id) Id.
  Proof.
    refine {| run := λ pair Φ, let e := reason msg pair.2 in
      run (graph_clear γ δ) tt (λ _, run (graph_raise γ δ) (Some e) (λ _, Φ e)) |}.
    iIntros (pair Φ Ψ) "H Hk". iApply (run_wand (graph_clear γ δ) with "H").
    iIntros (_) "H". iApply (run_wand (graph_raise γ δ) with "H").
    iIntros (_) "H". by iApply "Hk".
  Defined.

  Definition invoke := FastInput.entry entries inspect retain replace.
  Definition raw := FastInput.raw entries inspect retain replace.
  Definition entry := FastInput.published hold entries inspect retain replace.

  Lemma realize_replace msg : realizable (replace msg).
  Proof.
    iIntros ([x e] Φ) "H".
    iMod (realize_clear γ δ tt _ with "H") as (_) "H".
    iMod (realize_raise γ δ (Some (reason msg e)) _ with "H") as (_) "H".
    by iExists (reason msg e).
  Qed.

  Lemma implemented : FastInput.implemented entries inspect retain replace.
  Proof.
    split; first apply realize_inspect.
    split; first apply realize_reindex, GraphCopy.realize_worker.
    split; last apply realize_replace.
    split; first apply realize_reindex, GraphCopy.realize_worker.
    split; first apply realize_storage_read.
    split; [apply ConvertIterator.realize_invoke|apply realize_reindex, realize_drop].
  Qed.
  Lemma realize_invoke : realizable invoke.
  Proof. exact (FastInput.realize _ _ _ _ implemented). Qed.
  Lemma realize_raw : realizable raw.
  Proof. exact (FastInput.realize_raw _ _ _ _ implemented). Qed.
  Lemma realize_entry : realizable entry.
  Proof. exact (FastInput.realize_published _ _ _ _ _ implemented). Qed.

  Lemma retain_contract : ⊢ FastInput.retain_spec fb active hold retain.
  Proof.
    iIntros "!>" (x w _) "Hx [%Hcache Hw]". iDestruct "Hw" as (rs) "Hw".
    iAssert ⌜live (heap w) x⌝%I as %Hx.
    { iDestruct "Hw" as "[(_ & _ & [Hs _] & _) _]". by iApply (sequence_root_live with "Hs Hx"). }
    iExists w,rs. iFrame "Hw". iSplit; first done. iIntros "Hw Hr".
    iSplit; first done. iFrame "Hx Hr". iSplit; first done. by iExists _.
  Qed.

  Lemma get_contract : ⊢ rooted_operation active hold (first_iter cv) get.
  Proof.
    iIntros "!>" (x w) "Hx [%Hcache Hw]". iDestruct "Hw" as (rs) "Hw".
    iDestruct (GraphList.sound with "Hw") as %(Hsafe & Hok & _).
    iExists w,rs. iFrame "Hw".
    iSplit; first by iPureIntro; apply valid_opening.
    iIntros "Hw Hr". iExists (GraphFast.first cfg refusal x w).2.
    iSplit; first done. iFrame "Hx Hr". iSplit; last by iExists _.
    iPureIntro. by apply cached_after.
  Qed.

  Lemma test_contract : ⊢ exception_test_spec active matches test.
  Proof.
    iIntros "!>" (e w) "Hw". iExists w,(Some e),(matches e). iFrame.
    iSplit; first done. iIntros "$". done.
  Qed.

  Lemma drop_contract : ⊢ drop_value_spec active hold (drop_ref cv) drop.
  Proof.
    iIntros "!>" (x err w) "Hx [%Hcache Hw]". iDestruct "Hw" as (rs) "[Hw Hr]".
    iPoseProof (GraphCollectionDrop.drop cfg γ η δ ζ w rs err x with "Hw Hx") as "H".
    iApply (run_wand (graph_drop γ) with "H"). iIntros (_) "Hw". iExists w.
    iSplit; first done. iSplit; first done. iExists _. by iFrame.
  Qed.

  Lemma replace_contract q msg :
    ⊢ explanation_spec active hold matches (explain fb msg) (message q msg) (replace q).
  Proof.
    iIntros "!>" (x e w _) "-> Hx [%Hcache Hw]". iDestruct "Hw" as (rs) "Hw".
    iDestruct (GraphList.sound with "Hw") as %(Hsafe & _).
    iDestruct "Hw" as "[Hw Hr]".
    iPoseProof (GraphCollection.clear_error cfg γ η δ ζ rs w e with "Hw") as "H".
    iApply (run_wand (graph_clear γ δ) with "H"). iIntros (_) "Hw".
    iPoseProof (install_error cfg γ η δ ζ rs w (reason msg e)
      (fault_live _ _ Hsafe _) with "Hw") as "H".
    iApply (run_wand (graph_raise γ δ) with "H"). iIntros (_) "Hw".
    iExists w. iSplit; first done. iSplit; first done. iFrame "Hx".
    iSplit; first done. iExists rs. by iFrame.
  Qed.

  Lemma services : ⊢ ListConversion.services cv active hold entries.
  Proof.
    iSplit; first iApply get_contract. iSplit; first iApply test_contract.
    iSplit; last iApply drop_contract.
    iApply (ConvertIterator.rooted cfg γ η δ ζ empty f n refusal ListPayload base).
  Qed.

  Lemma operations :
    ⊢ FastInput.operations cv fb active hold message entries inspect retain replace.
  Proof.
    iSplit; first iApply inspect_ok. iSplit; first iApply retain_contract.
    iSplit; first iApply services. iIntros "!>" (q msg). iApply replace_contract.
  Qed.

  Lemma shape : FastInput.shape cv fb.
  Proof.
    intros x msg w y after _ Hrun.
    exact (ConversionProgram.result_shape p (λ _, report_message cfg detail msg)
      (GraphCollectionAPI.exact cfg ListPayload) BorrowInput x w y after
      (shaped_list cfg empty f n refusal matches base ops) Hrun).
  Qed.

  Lemma implementation : ⊢ fast_spec active loan profile message entry.
  Proof.
    iApply (FastInput.implementation cv fb active hold message entries
      inspect retain replace shape). iApply operations.
  Qed.

  Lemma execute x msg w :
    let answer := result_of x msg w in
    hold x -∗ active w None ==∗ hold x ∗ success_refs hold answer.1 ∗
      active answer.2 (pending answer.1).
  Proof.
    intros answer. iIntros "Hx Hw".
    iPoseProof (FastInput.run_input cv fb active hold message entries inspect retain replace
      x msg msg w shape with "[] Hx [//] Hw") as "H"; first iApply operations.
    iMod (realize_invoke (x,msg) _ with "H") as (out) "H".
    iDestruct "H" as (after Hstep) "([[Hx _] Hr] & Hw)".
    apply (GraphFast.computed cfg empty f n refusal matches detail base ops x msg w)
      in Hstep as [-> ->]. by iFrame.
  Qed.
End Fast.
