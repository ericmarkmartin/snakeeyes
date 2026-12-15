From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectProgram Indexed Collections
  SequenceIterator SequenceStorage HintExample ArrayDrainExample GraphCollection
  GraphCopy GraphConvert ConvertIterator.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods GraphHandles CountedGraph
  GraphList Realization GraphCopy RootedOperation Collections GraphConvert.

Section Script.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Variable empty : option Id.
  Variable f : failure.
  Variable n : Length.length_value maximum.
  Variable refusal : Id -> obj.
  Variable k : array_kind.
  Local Notation state := (queue_state Id).
  Local Notation result := (api_result Id Id).
  Local Notation service := (binding Σ Id result).
  Local Notation loan := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation acquired := (with_return (@Some Id)).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation active := (GraphCopy.runtime cfg γ η δ ζ empty).
  Local Notation drain := (GraphCollection.convert cfg f n k).
  Local Notation select := (plan cfg empty f n refusal k).
  Local Notation slow := (ConvertIterator.iterate cfg empty f n refusal k).
  Local Notation op := (sequence_op k).
  Implicit Types (w : state) (rs : gmultiset Id) (x y : Id).

  Definition queue_worker : service.
  Proof.
    refine {| run := λ _ Φ, (∃ w rs, let reply := drain w in
      store w rs None ∗
      (store reply.2 (acquired rs reply.1) (pending reply.1) -∗
        success_refs hold reply.1 -∗ Φ reply.1))%I |}.
    iIntros (x Φ Ψ) "H Hk". iDestruct "H" as (w rs) "[Hw H]".
    iExists w,rs. iFrame. iIntros "Hw Hr". iApply "Hk". by iApply ("H" with "Hw Hr").
  Defined.

  Definition handler := GraphConvert.branch cfg γ η δ ζ select queue_worker.

  Lemma realize_queue : realizable queue_worker.
  Proof.
    iIntros (x Φ) "H". iDestruct "H" as (w rs) "[Hw Hk]".
    iMod (GraphList.collect cfg γ η δ ζ w rs f n k with "Hw") as "[Hw Hr]".
    iModIntro. iExists (drain w).1. by iApply ("Hk" with "Hw Hr").
  Qed.
  Lemma realize_handler : realizable handler.
  Proof. apply GraphConvert.realize_branch, realize_queue. Qed.

  Lemma run_handler w rs x (Φ : result -> iProp Σ) :
    cached cfg empty w -> let reply := slow x w in
    store w rs None -∗
    (store reply.2 (acquired rs reply.1) (pending reply.1) -∗
      success_refs hold reply.1 -∗ Φ reply.1) -∗ run handler x Φ.
  Proof.
    intros Hcache. cbv zeta. iIntros "Hw Hk".
    iExists w,rs,(select w x). iFrame. iSplit; first done. iIntros "Hw".
    rewrite /ConvertIterator.iterate. destruct (select w x) as [cmd|] eqn:Hcmd.
    - iDestruct (GraphList.sound with "Hw") as %(Hsafe & Hok & _).
      have Hvalid := valid_plan cfg empty f n refusal k w x cmd Hsafe Hok Hcache Hcmd.
      iExists w,rs. by iFrame.
    - iExists w,rs. by iFrame.
  Qed.

  Variable base : collection_model state Id Id.
  Local Notation queued := (from_queue cfg empty f n refusal base).
  Local Notation m := (ConvertIterator.model cfg empty f n refusal base).
  Local Notation call := (collect_call m op).
  Local Notation result_of := (compute cfg empty f n refusal base k).

  Definition invoke := GraphConvert.invoke cfg γ η δ ζ empty queued op handler.
  Definition entry := GraphConvert.entry cfg γ η δ ζ empty queued op handler.

  Lemma realize_invoke : realizable invoke.
  Proof. apply GraphConvert.realize_invoke, realize_handler. Qed.
  Lemma realize_entry : realizable entry.
  Proof. apply GraphConvert.realize_entry, realize_handler. Qed.

  Lemma handler_contract :
    ⊢ fallback_spec cfg γ η δ ζ empty queued op handler.
  Proof.
    iIntros "!>" (w rs x _ Hnone Hcache) "Hx Hw".
    iDestruct (GraphList.sound with "Hw") as %(Hsafe & Hok & _).
    iApply (run_handler w rs x _ Hcache with "Hw"). iIntros "Hw Hr".
    iExists (slow x w).2. iFrame. iPureIntro. split.
    - by apply (iterated_at cfg empty f n refusal base k x w Hcache Hnone).
    - by apply cached_iterate.
  Qed.

  Lemma implementation : ⊢ collect_spec m active loan op entry.
  Proof. iApply GraphConvert.implementation. iApply handler_contract. Qed.

  (* The composed entry has a stronger counted contract. This rule
     keeps the exact external multiplicity for the next operation. *)
  Lemma execute w rs x :
    cached cfg empty w -> let reply := result_of x w in
    hold x -∗ store w rs None ==∗
    hold x ∗ store reply.2 (acquired rs reply.1) (pending reply.1) ∗
      success_refs hold reply.1 ∗ ⌜cached cfg empty reply.2⌝.
  Proof.
    intros Hcache reply. iIntros "Hx Hw".
    have Hallow : allowed m op w x by destruct k.
    iPoseProof (GraphConvert.counted cfg γ η δ ζ empty queued op handler w rs x
      Hallow Hcache with "[] Hx Hw") as "H"; first iApply handler_contract.
    iMod (realize_invoke x _ with "H") as (out) "H".
    iDestruct "H" as (after [Hstep Hcache']) "(Hx & Hw & Hr)".
    apply (ConvertIterator.computed cfg empty f n refusal base k x w Hcache)
      in Hstep as [-> ->]. by iFrame.
  Qed.

  Lemma rooted :
    ⊢ rooted_operation active hold (λ x, related (result_of x)) invoke.
  Proof.
    iIntros "!>" (x w) "Hx Hw".
    iAssert ⌜cached cfg empty w⌝%I as %Hcache. { iDestruct "Hw" as "[$ _]". }
    have Hallow : allowed m op w x by destruct k.
    iPoseProof (GraphConvert.run_call cfg γ η δ ζ empty queued op handler w x
      Hallow with "[] Hx Hw") as "H"; first iApply handler_contract.
    iApply (run_wand invoke with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "Hr". iExists after. iFrame.
    by apply (ConvertIterator.computed cfg empty f n refusal base k x w Hcache) in Hstep.
  Qed.
End Script.
