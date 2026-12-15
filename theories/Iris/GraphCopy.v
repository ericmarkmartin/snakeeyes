From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed SequenceStorage
  SequenceProducts GraphCollection GraphCollectionAPI GraphList GraphCopy.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods ObjectCall
  SequenceStorage SequenceProducts QueueSchedule GraphHandles GraphIndicator
  GraphRoots CountedGraph GraphCollection GraphList Loan StorageRead
  Publication Realization RealizeEffects RealizePublication RealizeOwned.

Section Copy.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation result := (api_result Id Id).
  Local Notation ops := (operations cfg).
  Local Notation loan := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation acquired := (with_return (@Some Id)).
  Local Notation state_at := (managed cfg γ η δ ζ).
  Local Notation run_copy := (GraphCopy.perform cfg).
  Implicit Types (w : state) (rs : gmultiset Id) (x y : Id) (k : array_kind)
    (xs later : list Id) (cmd : copy_request Id).

  Lemma issue w rs err x :
    live (heap w) x ->
    state_at w rs err ==∗ state_at w (rs ⊎ {[+ x +]}) err ∗ hold x.
  Proof.
    iIntros (Hx) "[(%Hsafe & Hw & Hq & He) Hr]".
    iMod (QueueSchedule.pin γ η _ _ _ _ _ Hx with "Hq") as "[Hq $]".
    have Heq : with_indicator rs err ⊎ {[+ x +]} = with_indicator (rs ⊎ {[+ x +]}) err
      by destruct err; rewrite /with_indicator; multiset_solver.
    iEval (rewrite Heq) in "Hq". by iFrame.
  Qed.

  Lemma fresh_copy w rs k xs y later :
    spare w = y :: later -> items_live (graph w) xs ->
    state_at w rs None ==∗
    state_at (publish cfg w k xs y later) (rs ⊎ {[+ y +]}) None ∗ hold y.
  Proof.
    iIntros (Hspare Hlive) "Hw".
    iDestruct (GraphList.sound with "Hw") as %(Hsafe & Hok & _).
    iDestruct "Hw" as "[(_ & Hw & [Hs Hq] & He) [%Hp Hr]]".
    have Hfresh := GraphCollection.fresh cfg w y later Hsafe Hspare.
    iMod (copy_live_items ops γ η (graph w) (total rs (retained w) (waiting w)) k y xs
      Hlive Hfresh (classes cfg w Hsafe k) with "Hs") as "(Hs & Hd & $)".
    have Heq : total rs (retained w) (waiting w) ⊎ {[+ y +]} =
        total (rs ⊎ {[+ y +]}) (retained w) (waiting w) by rewrite /total; multiset_solver.
    iEval (rewrite Heq) in "Hs".
    iMod (ghost_var_update (publish cfg w k xs y later) with "Hw") as "Hw".
    have Hafter := safe_publish cfg w k xs y later Hsafe Hspare.
    iModIntro. iSplitL "Hw Hs Hq He"; first by iFrame.
    iSplit; first by iPureIntro; apply public_put.
    rewrite /= big_sepM_insert //=; last exact (fresh_row w y Hok Hfresh). by iFrame.
  Qed.

  Lemma update w rs cmd :
    valid w cmd -> let reply := run_copy w cmd in
    state_at w rs None ==∗
    state_at reply.2 (acquired rs reply.1) (pending reply.1) ∗ success_refs hold reply.1.
  Proof.
    intros Hvalid. cbv zeta. iIntros "Hw".
    destruct cmd as [x|k xs|e].
    - by iApply (issue with "Hw").
    - rewrite /GraphCopy.perform. destruct (spare w) as [|y later] eqn:Hspare.
      + iDestruct (GraphList.sound with "Hw") as %(Hsafe & _).
        iMod (GraphList.fail _ _ _ _ _ _ _ _ (memory_live _ _ Hsafe) with "Hw") as "$". done.
      + by iApply (fresh_copy with "Hw").
    - iMod (GraphList.fail _ _ _ _ _ _ _ e Hvalid with "Hw") as "$". done.
  Qed.

  Definition worker : binding Σ (copy_request Id) result.
  Proof.
    refine {| run := λ cmd Φ, (∃ w rs, let reply := run_copy w cmd in
      ⌜valid w cmd⌝ ∗ state_at w rs None ∗
      (state_at reply.2 (acquired rs reply.1) (pending reply.1) -∗
        success_refs hold reply.1 -∗ Φ reply.1))%I |}.
    iIntros (cmd Φ Ψ) "H Hk". iDestruct "H" as (w rs) "(%Hv & Hw & H)".
    iExists w,rs. iFrame. iSplit; first done.
    iIntros "Hw Hr". iApply "Hk". by iApply ("H" with "Hw Hr").
  Defined.

  Lemma realize_worker : realizable worker.
  Proof.
    iIntros (cmd Φ) "H". iDestruct "H" as (w rs) "(%Hv & Hw & Hk)".
    iMod (update w rs cmd Hv with "Hw") as "[Hw Hr]".
    iModIntro. iExists (run_copy w cmd).1. by iApply ("Hk" with "Hw Hr").
  Qed.

  Context {A : Type}.
  Variable decode : state -> A -> option (copy_request Id).
  Definition resolve := storage_read (λ w rs, state_at w rs None) decode.
  Definition invoke := loan_binding resolve worker.
  Definition raw := publish_binding invoke publish_logical.
  Definition entry := owned_binding (E:=Id) (@eq (option Id)) loan raw.

  Lemma realize_invoke : realizable invoke.
  Proof. apply realize_loan; [apply realize_storage_read|apply realize_worker]. Qed.
  Lemma realize_raw : realizable raw.
  Proof. apply realize_publication; [apply realize_invoke|apply realize_logical]. Qed.
  Lemma realize_entry : realizable entry.
  Proof. apply realize_owned, realize_raw. Qed.

  Lemma command w rs arg cmd (Φ : result -> iProp Σ) :
    decode w arg = Some cmd -> valid w cmd ->
    let reply := run_copy w cmd in
    state_at w rs None -∗
    (state_at reply.2 (acquired rs reply.1) (pending reply.1) -∗
      success_refs hold reply.1 -∗ Φ reply.1) -∗ run invoke arg Φ.
  Proof.
    intros Hcmd Hv. cbv zeta. iIntros "Hw Hk".
    iExists w,rs,cmd. iFrame. iSplit; first done. iIntros "Hw".
    iExists w,rs. by iFrame.
  Qed.

  (* This version keeps the authoritative root count as well as the
     resource that a language binding would return to its caller. *)
  Lemma counted_call w rs arg cmd :
    decode w arg = Some cmd -> valid w cmd ->
    let reply := run_copy w cmd in
    state_at w rs None ==∗
    state_at reply.2 (acquired rs reply.1) (pending reply.1) ∗ success_refs hold reply.1.
  Proof.
    intros Hcmd Hv reply. iIntros "Hw".
    iAssert (run invoke arg (λ r,
      state_at reply.2 (acquired rs r) (pending r) ∗ success_refs hold r ∗ ⌜r = reply.1⌝))%I
      with "[Hw]" as "H".
    { iApply (command w rs arg cmd _ Hcmd Hv with "Hw"). iIntros "$ $". done. }
    iMod (realize_invoke _ _ with "H") as (out) "(Hw & Hr & ->)". by iFrame.
  Qed.

  Variable empty : option Id.
  Definition runtime w err := (⌜cached cfg empty w⌝ ∗ GraphList.runtime cfg γ η δ ζ w err)%I.

  Lemma run_call w arg cmd (action : effect state Id Id) (Q : result -> state -> iProp Σ) :
    decode w arg = Some cmd -> valid w cmd ->
    let reply := run_copy w cmd in
    action w reply.1 reply.2 ->
    Q reply.1 reply.2 -∗ runtime w None -∗ run_effect runtime entry arg action w Q.
  Proof.
    intros Hcmd Hv reply Hstep. iIntros "HQ [%Hcached Hw]".
    iDestruct "Hw" as (rs) "Hw".
    iDestruct (GraphList.sound with "Hw") as %(Hsafe & Hok & _).
    have Hafter := cached_after cfg empty w cmd Hsafe Hok Hcached.
    iApply (publish_run runtime hold (@eq (option Id)) loan invoke publish_logical
      arg action w Q with "[]"); first iApply logical_publication.
    iApply (command w rs arg cmd _ Hcmd Hv with "Hw"). iIntros "Hw Hr".
    iExists reply.2. iSplit; first done. iFrame "HQ Hr".
    iSplit; first done. by iExists _.
  Qed.
End Copy.
