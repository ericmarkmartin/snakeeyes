From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Collections SequenceIterator
  SequenceStorage GraphCollection GraphCollectionAPI GraphCopy GraphConvert.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods ObjectCall GraphHandles
  CountedGraph GraphList StorageRead Publication Realization Argument RealizeEffects
  RealizePublication GraphCopy CollectionCall Collections.

Section Branch.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation result := (api_result Id Id).
  Local Notation service := (binding Σ Id result).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation copier := (GraphCopy.worker cfg γ η δ ζ).
  Implicit Types (iter : service).

  Variable project : state -> Id -> option (copy_request Id).
  Definition inspect := storage_read (λ w rs, store w rs None) (λ w x, Some (project w x)).

  Definition branch iter : service.
  Proof.
    refine {| run := λ x Φ, run inspect x (λ plan, match plan with
      | Some cmd => run copier cmd Φ
      | None => run iter x Φ
      end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand inspect with "H").
    iIntros ([cmd|]) "H".
    - by iApply (run_wand copier with "H Hk").
    - by iApply (run_wand iter with "H Hk").
  Defined.

  Lemma realize_branch iter : realizable iter -> realizable (branch iter).
  Proof.
    iIntros (Hiter x Φ) "H".
    iMod (realize_storage_read _ _ x _ with "H") as ([cmd|]) "H".
    - by iApply (GraphCopy.realize_worker with "H").
    - by iApply (Hiter with "H").
  Qed.
End Branch.

Section Dispatch.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Variable empty : option Id.
  Local Notation state := (queue_state Id).
  Local Notation result := (api_result Id Id).
  Local Notation service := (binding Σ Id result).
  Local Notation loan := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation acquired := (with_return (@Some Id)).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation run_copy := (GraphCopy.perform cfg).
  Local Notation active := (GraphCopy.runtime cfg γ η δ ζ empty).
  Implicit Types (w : state) (rs : gmultiset Id) (x : Id) (iter : service).

  Variable base : collection_model state Id Id.
  Local Notation m := (GraphConvert.model cfg empty base).
  Variable op : Runtime.Collections.collect.
  Local Notation pick := (choose cfg empty base op).
  Local Notation action := (collect_call m op).

  Definition invoke := branch cfg γ η δ ζ pick.
  Definition raw iter := publish_binding (invoke iter) publish_logical.
  Definition entry iter := owned_binding (E:=Id) (@eq (option Id)) loan (raw iter).

  Lemma realize_invoke iter : realizable iter -> realizable (invoke iter).
  Proof. apply realize_branch. Qed.
  Lemma realize_raw iter : realizable iter -> realizable (raw iter).
  Proof. intros Hi. apply realize_publication; [by apply realize_invoke|apply realize_logical]. Qed.
  Lemma realize_entry iter : realizable iter -> realizable (entry iter).
  Proof. intros Hi. by apply realize_owned, realize_raw. Qed.

  (* A successful publication transfers exactly one extra root, even
     when a tuple is returned untouched. The iterator path can reenter
     and change the world, subject to the chosen materialize relation. *)
  Definition post w rs x (out : result) :=
    (∃ after, ⌜action x w out after ∧ cached cfg empty after⌝ ∗
      hold x ∗ store after (acquired rs out) (pending out) ∗ success_refs hold out)%I.
  Definition fallback_spec iter :=
    (□ ∀ w rs x, ⌜allowed m op w x⌝ -∗ ⌜pick w x = None⌝ -∗ ⌜cached cfg empty w⌝ -∗
      hold x -∗ store w rs None -∗ run iter x (post w rs x))%I.

  Lemma counted iter w rs x :
    allowed m op w x -> cached cfg empty w ->
    fallback_spec iter -∗ hold x -∗ store w rs None -∗
    run (invoke iter) x (post w rs x).
  Proof.
    iIntros (Hallow Hcache) "#Hiter Hx Hw".
    iExists w,rs,(pick w x). iFrame "Hw". iSplit; first done. iIntros "Hw".
    destruct (pick w x) as [cmd|] eqn:Hpick; last by iApply ("Hiter" with "[//] [//] [//] Hx Hw").
    iDestruct (GraphList.sound with "Hw") as %(Hsafe & Hok & Hclosed).
    iExists w,rs. iFrame "Hw".
    iSplit; first by iPureIntro; eapply valid_choice.
    iIntros "Hw Hr". iExists (run_copy w cmd).2. iFrame.
    iPureIntro. split; last exact (cached_after cfg empty w cmd Hsafe Hok Hcache).
    apply (GraphConvert.computed cfg empty base op w x cmd _ _ Hcache Hpick).
    by destruct (run_copy w cmd).
  Qed.

  Lemma run_call iter w x :
    allowed m op w x ->
    fallback_spec iter -∗ hold x -∗ active w None -∗
    run_effect active (invoke iter) x (action x) w (λ out _, hold x ∗ success_refs hold out).
  Proof.
    iIntros (Hallow) "Hiter Hx [%Hcache Hw]". iDestruct "Hw" as (rs) "Hw".
    iApply (run_wand (invoke iter) with "[Hiter Hx Hw]").
    { iApply (counted iter w rs x Hallow Hcache with "Hiter Hx Hw"). }
    iIntros (out) "H". iDestruct "H" as (after [Hstep Hcached]) "(Hx & Hw & Hr)".
    iExists after. iSplit; first done. iFrame "Hx Hr". iSplit; first done. by iExists _.
  Qed.

  Lemma implementation iter :
    fallback_spec iter -∗ collect_spec m active loan op (entry iter).
  Proof.
    iIntros "#Hiter !>" (p x w Hallow) "[-> Hx] Hw".
    iApply (publish_run active hold (@eq (option Id)) loan (invoke iter) publish_logical
      x (action x) w (λ _ _, loan x x) with "[]"); first iApply logical_publication.
    iApply (run_effect_wand with "[Hx Hw]").
    { iApply (run_call iter w x Hallow with "Hiter Hx Hw"). }
    iIntros (out after _) "[Hx Hr]". by iFrame.
  Qed.
End Dispatch.

Section ListTuple.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Variable empty : option Id.
  Variable base : collection_model (queue_state Id) Id Id.

  (* PyList_AsTuple needs no iterator service, even for a subclass. *)
  Definition unused : binding Σ Id (api_result Id Id) :=
    reindex_binding (GraphCopy.worker cfg γ η δ ζ) (λ _, ReportError (memory cfg)).

  Definition as_tuple := entry cfg γ η δ ζ empty base ListTuple unused.

  Lemma realize_tuple : realizable as_tuple.
  Proof. apply realize_entry, realize_reindex, GraphCopy.realize_worker. Qed.

  Lemma list_tuple_contract :
    ⊢ collect_spec (GraphConvert.model cfg empty base) (GraphCopy.runtime cfg γ η δ ζ empty)
      (graph_handle γ) ListTuple as_tuple.
  Proof.
    iApply implementation. iIntros "!>" (w rs x [xs Hxs] Hnone).
    by rewrite (list_tuple cfg empty base w x xs Hxs) in Hnone.
  Qed.
End ListTuple.
