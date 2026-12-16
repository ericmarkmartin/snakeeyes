From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result BuilderProfile.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Sequences Length Items
  ReturnObject ReturnTyping.

Definition project_item {F} (i : Z) : code (result_call F) :=
  BindItem 0 i (ReturnObject 0).

Definition output_identity {Id} (r : api_result Id Id) :=
  match r with Returned y => y | Raised e => e end.

Section Ledger.
  Context `{Countable Id}.
  Implicit Types (outside : gmultiset Id) (x y fault : Id).

  (* The reserved exception and the argument each contribute a
     distinct occurrence. On return only the argument is replaced. *)
  Definition projection_roots outside fault x :=
    outside ⊎ {[+ fault +]} ⊎ {[+ x +]}.

  Lemma published_balance outside fault x y :
    ((projection_roots outside fault x ⊎ {[+ y +]}) ⊎ {[+ y +]})
      ∖ {[+ y +]} ∖ {[+ x +]} = projection_roots outside fault y.
  Proof. unfold projection_roots. multiset_solver. Qed.

  Lemma pending_balance outside fault x :
    (projection_roots outside fault x ⊎ {[+ fault +]}) ∖ {[+ x +]} =
      projection_roots outside fault fault.
  Proof. unfold projection_roots. multiset_solver. Qed.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable outside : gmultiset Id.
  Variable fault : Id.

  Definition projection_ownership w x : iProp Σ :=
    (sequence_store γ η w (projection_roots outside fault x) ∗
      root γ fault ∗ root γ x)%I.

  (* Forgetting the exact root multiset yields the ordinary calling
     convention. A raised result belongs in the runtime indicator. *)
  Lemma projection_handoff (w : sequence_state Id) (r : api_result Id Id) :
    projection_ownership (storage w) (output_identity r) -∗
      graph_runtime objects γ id (sequence_extra fault γ η) w (pending_error r) ∗
      caller_owns γ r.
  Proof.
    rewrite state_store. iIntros "(Hs & Hfault & Hr)".
    destruct r; simpl; iFrame; iExists _; by iFrame.
  Qed.

  Local Notation world := (sequence_state Id).
  Context {Slot F : Type} (m : runtime_model world Id Slot F).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state (result_world world Id) Id)}.
  Variable δ : gname.
  Local Notation active := (return_model m).
  Local Notation token := (machine_token δ).
  Implicit Types (w : world) (i : Z) (header : sequence_header Id)
    (family : array_kind) (items : list Id).

  (* Keep an exact multiset through the three instructions. A hit
     promotes a borrow, publishes a separate root and releases both
     locals. A miss adds a pending root and releases just the receiver. *)
  Theorem wp_project w x q header family items i :
    read_payload m i = item_action fault i ->
    token ((w,None),None) -∗ projection_ownership (storage w) x -∗
    published γ η x q header family items -∗
    program_wp active δ (Running [x] (project_item i))
      (λ status, let r := item_result fault items i in
        ⌜status = result_status r⌝ ∗ token ((w,result_channel r),pending_error r) ∗
        projection_ownership (storage w) (output_identity r) ∗
        published γ η x q header family items)%I.
  Proof.
    iIntros (Hread) "Ht (Hs & Hfault & Hx) Hpub".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow.
    iApply (wp_bind_item active δ [x] [] 0 i x); first done.
    iExists (w,None). iFrame "Ht". iSplit.
    { iPureIntro. exists (item_result fault items i), (w,None).
      split; first done. split; last done. rewrite Hread. by exists header, family, items. }
    iIntros (r [after channel] [_ [Hstep Hchannel]]) "Ht".
    simpl in Hchannel. subst channel. rewrite Hread in Hstep.
    apply (item_exact _ _ _ _ _ _ _ _ _ Hrow) in Hstep. simpl in Hstep.
    destruct Hstep as [-> ->]. rewrite /item_result.
    destruct (at_index items i) as [y|] eqn:Hindex.
    - set policy := BuilderProfile (λ _, sequence_class header) (λ _, maximum m)
        (λ _, fault) (λ _, fault).
      iMod (retain_projection (builder_effects policy) _ _ _ _ _ _ _ _ _ _ _ Hindex
        with "Hs Hpub") as "(Hs & Hpub & Hy)".
      iModIntro. iApply (wp_call active δ [y;x] PublishResult 0 y); first done.
      iExists (w,None). iFrame "Ht". iSplit.
      { iPureIntro. by exists (Returned tt), (w,Some y). }
      iIntros (r after [_ [-> ->]]) "Ht".
      iDestruct (sequence_root_live with "Hs Hy") as %Hy.
      iMod (root_from_sequence _ _ _ _ y Hy with "Hs") as "[Hs Hr]".
      iModIntro. iApply (wp_constant with "Ht"). iIntros "Ht".
      iMod (release_sequence_root with "Hs Hy") as "Hs".
      iMod (release_sequence_root with "Hs Hx") as "Hs".
      iEval (rewrite published_balance) in "Hs".
      iModIntro. rewrite /projection_ownership. by iFrame.
    - iDestruct (sequence_root_live with "Hs Hfault") as %He.
      iMod (root_from_sequence _ _ _ _ fault He with "Hs") as "[Hs He]".
      iMod (release_sequence_root with "Hs Hx") as "Hs".
      iEval (rewrite pending_balance) in "Hs".
      iModIntro. iApply program_finished. rewrite /projection_ownership. by iFrame.
  Qed.
End Ledger.
