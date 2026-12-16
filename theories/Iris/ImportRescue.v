From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph Tracing LastRoot
  Weakrefs WeakStorage WeakFrame CacheProgram CacheScene ImportScene ByteImportScene
  ByteLifetime ImportRescue RescueGraph.
From SnakeEyes.Iris Require Import Ownership Collection Tracing GraphBootstrap WeakStorage
  WeakFrame WeakHandoff EdgeInstall RegisteredResult CountedTransition ImportPrefix
  ByteImportRunner ResultObserver ByteLifetime RescueReady.

Local Notation target_fact γ := (object_fact γ transient 1 data).
Local Notation mapped γ := (object_fact γ primary 1 pair_data).
Local Notation watch_fact γ :=
  (object_fact γ observer 1 (weak_record 0 (Some listener))).
Local Notation origin κ := (weak_origin κ observer WeakRef transient).
Local Notation evidence := (tested watch pool observer transient listener).
Local Notation view := (read_weak (stored_weak watch) AcquireTarget observer).

Section Run.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (weak_link nat),
    !ghost_varG Σ (ImportScene.state * option nat)}.

  Definition preparing γ η κ :=
    (root γ primary ∗ root γ name ∗ object_fact γ primary 1 data ∗ target_fact γ ∗
      observed watch pool observer transient listener γ η κ borrowed before)%I.

  Definition owners γ κ :=
    (root γ primary ∗ root γ observer ∗ mapped γ ∗ target_fact γ ∗
      watch_fact γ ∗ origin κ ∗ ghost_map_auth κ 1 (links linked) ∗ ⌜evidence⌝)%I.

  Definition cached γ η κ s :=
    (owners γ κ ∗ counted γ (weak_heap linked) η s stable None)%I.

  Definition returned_again γ η κ :=
    (owners γ κ ∗ returned γ (weak_heap linked) η stable (Returned transient) repeated)%I.

  (* The mapping is the sole initial root. Once the candidate and
     decoded name exist, the observer saves the key and a weak link.
     It takes no additional strong reference to the candidate. *)
  Lemma start :
    ⊢ |==> ∃ γ η κ, preparing γ η κ.
  Proof.
    have Hroots : rooted pool table.
    { intros x. rewrite /table gmultiset_elem_of_singleton. intros ->.
      apply check_live_exact. by vm_compute. }
    iMod (bootstrap_graph pool table closed_pool Hroots) as (γ) "([Hs Hfacts] & _ & Hroots)".
    iEval (rewrite /table big_sepMS_singleton) in "Hroots".
    have Hp : records pool !! primary = Some data by vm_compute.
    have Ht : delete primary (records pool) !! transient = Some data by vm_compute.
    iEval (rewrite /group_facts (big_sepM_delete _ _ _ _ Hp)
      (big_sepM_delete _ _ _ _ Ht)) in "Hfacts".
    iDestruct "Hfacts" as "(Hp & Ht & _)".
    iMod (ghost_var_alloc (begin,(None : option nat))) as (η) "Hv".
    iMod (prepare_bytes source pool γ η encoded begin table name begin transient
      loaded hooks_ready decoded_ready key_decoded key_loaded with "[Hs Hv]")
      as "(Hkey & Habs & Htmp & Hout & Hs & Hv & _)"; first by iFrame.
    iMod (root_acquire γ pool _ name live_name with "Hs") as "[Hs Hsaved]".
    set held := borrowed ⊎ {[+ name +]} ⊎ {[+ name +]} ⊎ {[+ transient +]}.
    have Hrs : table ⊎ {[+ name +]} ⊎ {[+ name +]} ⊎ {[+ transient +]} ⊎
      {[+ transient +]} ⊎ {[+ name +]} = held ⊎ {[+ transient +]}.
    { unfold held,borrowed. multiset_solver. }
    iEval (simpl; rewrite Hrs) in "Hs".
    iMod (observe_result watch pool observer transient listener γ η held loaded
      observer_fresh observer_class listener_live eq_refl with "[Hout Hs Hv]") as (κ) "H".
    { iFrame "Hout Hv". simpl. iExact "Hs". }
    iMod (drop_temporaries ops watch pool observer transient listener γ η κ
      borrowed name loaded with "Hkey Habs Htmp H") as "[H _]".
    iModIntro. iExists γ,η,κ. iFrame "Hroots Hsaved Hp Ht". iExact "H".
  Qed.

  (* Publish the key and the promoted value as strong edges. The
     intermediate key-only graph admits no reentry. The next observer
     sees the pair, with no caller-owned value root left over. *)
  Lemma install_pair γ κ :
    weak_store γ κ watched ((stable ⊎ {[+ transient +]}) ⊎ {[+ name +]}) -∗
    object_fact γ primary 1 data -∗ root γ name -∗ root γ transient ==∗
    weak_store γ κ linked stable ∗ mapped γ.
  Proof.
    iIntros "Hs Hd Hkey Hobj".
    iEval (rewrite -key_prior) in "Hs".
    iMod (give_slot γ κ key_only (stable ⊎ {[+ transient +]}) primary key_data
      [] [] name key_record eq_refl with "Hs Hd Hkey") as "[Hs Hd]".
    iEval (rewrite -pair_prior) in "Hs".
    iApply (give_slot γ κ linked stable primary pair_data [name] [] transient
      pair_record eq_refl with "Hs Hd Hobj").
  Qed.

  Lemma resurrect γ η κ :
    preparing γ η κ ==∗ cached γ η κ resurrected ∗
    ⌜view linked (Returned (Some transient)) linked⌝.
  Proof.
    iIntros "(Hp & Hsaved & Htable & Ht & %Hevidence & #Ho & Hr & Hd & Hlinks & Hresult)".
    iMod (release_root ops γ (weak_heap watched) η (borrowed ⊎ {[+ observer +]})
      (Returned transient) before with "Hresult") as "(Hs & Hv & _)".
    have Hrs : borrowed ⊎ {[+ observer +]} = stable ⊎ {[+ name +]}.
    { unfold borrowed,stable. multiset_solver. }
    iEval (rewrite Hrs) in "Hs".
    iMod (acquire_target watch γ κ watched (stable ⊎ {[+ name +]}) observer
      WeakRef transient with "[Hs Hlinks] Ho Hr") as "(Hs & Hr & Hnew & %Hread)";
      first by iFrame.
    have Hseen : weak_target (weak_heap watched) transient = Some transient by vm_compute.
    rewrite Hseen in Hread.
    iEval (rewrite Hseen) in "Hs Hnew".
    have Heq : stable ⊎ {[+ name +]} ⊎ {[+ transient +]} =
      stable ⊎ {[+ transient +]} ⊎ {[+ name +]} by multiset_solver.
    iEval (rewrite Heq) in "Hs".
    iMod (install_pair with "Hs Htable Hsaved Hnew") as "[Hs Htable]".
    iMod (read_kept γ κ watch linked stable observer WeakRef transient
      (λ _,retained) with "Hs Ho Hr") as "([Hs Hlinks] & Hr & %Hafter)".
    rewrite probe in Hafter.
    iModIntro. iSplit; last by iPureIntro; exact (proj1 Hafter).
    iFrame "Hp Hr Htable Ht Hd Ho Hlinks Hs". iSplit; first done. by iFrame.
  Qed.

  Lemma repeat_lookup γ η κ :
    cached γ η κ resurrected ==∗ returned_again γ η κ.
  Proof.
    iIntros "[$ Hw]".
    iApply (execute source (weak_heap linked) γ η encoded resurrected stable
      (Returned transient) repeated supported_after second with "Hw").
  Qed.

  Lemma close_again γ η κ :
    returned_again γ η κ ==∗ cached γ η κ (rescue transient None repeated).
  Proof.
    iIntros "[$ Hr]".
    iApply (release_root ops γ (weak_heap linked) η stable
      (Returned transient) repeated with "Hr").
  Qed.
End Run.
