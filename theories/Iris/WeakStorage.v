From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Result Weakrefs WeakStorage.
From SnakeEyes.Iris Require Import Ownership Allocation Collection Reference.

Definition weakΣ (Id : Type) `{Countable Id} : gFunctors :=
  #[objectsΣ Id; ghost_mapΣ Id (weak_link Id)].

Section Registry.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id)}.
  Implicit Types (γ : object_names) (κ : gname) (w : weak_world Id)
    (roots : gmultiset Id) (ref obj cb cls : Id) (k : weak_kind).

  Definition weak_store γ κ w roots : iProp Σ :=
    (object_store γ (weak_heap w) roots ∗ ghost_map_auth κ 1 (links w))%I.

  (* A persistent name for the historical association. It carries no
     root for either object and no claim that either is still live. *)
  Definition weak_origin κ ref k obj : iProp Σ :=
    (ref ↪[κ]□ ((k, obj) : weak_link Id))%I.

  Global Instance origin_persistent κ ref k obj : Persistent (weak_origin κ ref k obj).
  Proof. unfold weak_origin. apply _. Qed.

  Lemma new_weak_store γ h roots :
    object_store γ h roots ==∗ ∃ κ, weak_store γ κ (WeakWorld h ∅) roots.
  Proof.
    iIntros "Hs". iMod (ghost_map_alloc_empty (K := Id) (V := weak_link Id)) as (κ) "Hm".
    iModIntro. iExists κ. by iFrame.
  Qed.

  Lemma origin_agree κ ref k obj k' obj' :
    weak_origin κ ref k obj -∗ weak_origin κ ref k' obj' -∗ ⌜k = k' ∧ obj = obj'⌝.
  Proof.
    iIntros "Ha Hb". iDestruct (ghost_map_elem_agree with "Ha Hb") as %[=]. done.
  Qed.

  Lemma origin_view γ κ w roots ref k obj :
    weak_store γ κ w roots -∗ weak_origin κ ref k obj -∗
    ⌜links w !! ref = Some (k, obj)⌝.
  Proof. iIntros "[_ Hm] Href". iApply (ghost_map_lookup with "Hm Href"). Qed.

  Lemma release_weak_root γ κ w roots obj :
    weak_store γ κ w roots -∗ root γ obj ==∗ weak_store γ κ w (roots ∖ {[+ obj +]}).
  Proof.
    iIntros "[Hs $] Hobj". iApply (root_release with "Hs Hobj").
  Qed.

  Lemma promotion_blocks_collection γ κ w roots obj d group :
    group !! obj = Some (d : object_record Id) ->
    weak_store γ κ w roots -∗ root γ obj -∗ ⌜~outside (λ x, x ∈ roots) group⌝.
  Proof.
    iIntros (Hobj) "[Hs _] Hr". iDestruct (root_present with "Hs Hr") as %Hpresent.
    iPureIntro. intros Houtside. specialize (Houtside _ Hpresent). congruence.
  Qed.

  (* The scheduled callback and the weak reference have their own roots
     until all pending notifications have been attempted. *)
  Definition job_roots γ κ obj (job : Id * Id) : iProp Σ :=
    ((∃ k, weak_origin κ job.1 k obj) ∗ root γ job.1 ∗ root γ job.2)%I.

  Definition pending_jobs γ κ obj (jobs : list (Id * Id)) : iProp Σ :=
    ([∗ list] job ∈ jobs, job_roots γ κ obj job)%I.

  Lemma release_job_roots γ κ w roots obj jobs :
    weak_store γ κ w roots -∗ pending_jobs γ κ obj jobs ==∗ ∃ rs, weak_store γ κ w rs.
  Proof.
    revert roots. induction jobs as [|[ref cb] tail IH]; intros roots; iIntros "Hs Hjobs".
    - iModIntro. iExists roots. done.
    - iDestruct "Hjobs" as "[(_ & Hr & Hcb) Htail]".
      iMod (release_weak_root with "Hs Hr") as "Hs".
      iMod (release_weak_root with "Hs Hcb") as "Hs".
      iApply (IH with "Hs Htail").
  Qed.

  Lemma claim_listener γ κ w roots ref k obj cls cb :
    let after := remove_listener w ref cls in
    weak_store γ κ w roots -∗ weak_origin κ ref k obj -∗ retired γ obj -∗
    object_fact γ ref 1 (weak_record cls (Some cb)) ==∗
    weak_store γ κ after (roots ⊎ {[+ ref +]} ⊎ {[+ cb +]}) ∗
    object_fact γ ref 1 (weak_record cls None) ∗ job_roots γ κ obj (ref, cb) ∗
    ⌜inspect_weak w ref = Some (WeakEntry k None (Some cb)) ∧
      inspect_weak after ref = Some (WeakEntry k None None)⌝.
  Proof.
    iIntros (after) "[Hs Hm] #Hlink #Hdead Hd".
    iDestruct (ghost_map_lookup with "Hm Hlink") as %Horigin.
    iDestruct (object_lookup with "Hs Hd") as %Href.
    iDestruct (retired_absent with "Hs Hdead") as %[Hgone _].
    iDestruct (store_closed with "Hs") as %Hclosed.
    have Hcb : live (weak_heap w) cb.
    { apply (proj1 (Hclosed _ _ Href)). apply weak_edges. by right. }
    have Hne : ref ≠ obj.
    { intros ->. unfold object_at in Href. congruence. }
    iMod (root_acquire _ _ _ ref with "Hs") as "[Hs Hr]"; first by eexists.
    iMod (root_acquire _ _ _ cb Hcb with "Hs") as "[Hs Hcb]".
    iDestruct "Hs" as "(_ & %Hlive & Hmap & Hauth)".
    iMod (ghost_map_update (Some (weak_record cls None)) with "Hmap Hd") as "[Hmap Hd]".
    iModIntro. iSplitL "Hm Hmap Hauth".
    - rewrite /weak_store /object_store. iFrame. iPureIntro. split.
      + eapply removed_listener_closed; eassumption.
      + intros y Hy. by apply live_insert, Hlive.
    - iFrame "Hd". iSplit.
      + rewrite /job_roots /=. iFrame "Hr Hcb". by iExists k.
      + iPureIntro. rewrite (inspect_known _ _ _ _ _ Horigin Href)
          /after /remove_listener /inspect_weak /weak_target /= Horigin Hgone
          lookup_insert_eq lookup_insert_ne // Hgone. done.
  Qed.

  Context {E : Type}.
  Variable hooks : weak_hooks Id E.
  Local Notation model := (stored_weak hooks).

  Lemma create_weak γ κ w roots ref k obj listener :
    weak_heap w !! ref = None -> links w !! ref = None ->
    is_class (weak_heap w) (weak_class hooks k) -> live (weak_heap w) obj ->
    (forall cb, listener = Some cb -> live (weak_heap w) cb) -> supports_weak hooks w obj ->
    let cls := weak_class hooks k in
    let after := register_weak w ref cls k obj listener in
    weak_store γ κ w roots ==∗
    weak_store γ κ after (roots ⊎ {[+ ref +]}) ∗ root γ ref ∗ weak_origin κ ref k obj ∗
    object_fact γ ref 1 (weak_record cls listener) ∗
    ⌜make_weak model k obj listener w (Returned ref) after⌝.
  Proof.
    iIntros (Hfresh Hfree Hclass Hobj Hcb Hsupports c after) "[Hs Hm]".
    iMod (ghost_map_insert_persist ref (k, obj) with "Hm") as "[Hm Horigin]"; first done.
    iMod (object_allocate _ _ _ ref (weak_record c listener) Hfresh with "Hs") as "[Hs Hd]".
    { eapply record_valid_mono; [apply live_insert|by intros y; apply fresh_class_preserved|].
      by apply weak_record_valid. }
    iMod (root_acquire _ _ _ ref with "Hs") as "[Hs Hr]".
    { eexists. by rewrite /object_at lookup_insert_eq. }
    iModIntro. iFrame. iPureIntro. by apply allocation_result.
  Qed.

  Lemma reuse_weak γ κ w roots ref k obj :
    supports_weak hooks w obj -> inspect_weak w ref = Some (WeakEntry k (Some obj) None) ->
    weak_store γ κ w roots ==∗
    weak_store γ κ w (roots ⊎ {[+ ref +]}) ∗ root γ ref ∗
    ⌜make_weak model k obj None w (Returned ref) w⌝.
  Proof.
    iIntros (Hsupport Hview) "[Hs Hm]".
    have Href : live (weak_heap w) ref.
    { rewrite /inspect_weak in Hview. destruct (links w !! ref) as [[k' target']|]; last discriminate.
      destruct (weak_heap w !! ref) as [[d|]|] eqn:Hr; try discriminate. by exists d. }
    iMod (root_acquire _ _ _ _ Href with "Hs") as "[Hs $]".
    iModIntro. iFrame. iPureIntro. by apply reuse_result.
  Qed.

  Lemma borrow_target γ κ w roots ref k obj :
    weak_store γ κ w roots -∗ weak_origin κ ref k obj -∗ root γ ref -∗
    ⌜read_weak model BorrowTarget ref w (Returned (weak_target (weak_heap w) obj)) w⌝.
  Proof.
    iIntros "[Hs Hm] Horigin Hr".
    iDestruct (ghost_map_lookup with "Hm Horigin") as %Hentry.
    iDestruct (root_live with "Hs Hr") as %Hlive.
    iPureIntro. eapply linked_read; eassumption.
  Qed.

  (* Inspect and, on success, issue the root in one update of the same
     object store. The reference's own root is preserved in both cases. *)
  Lemma acquire_target γ κ w roots ref k obj :
    let result := weak_target (weak_heap w) obj in
    let more := match result with Some x => roots ⊎ {[+ x +]} | None => roots end in
    weak_store γ κ w roots -∗ weak_origin κ ref k obj -∗ root γ ref ==∗
    weak_store γ κ w more ∗ root γ ref ∗ indicator_root γ id result ∗
    ⌜read_weak model AcquireTarget ref w (Returned result) w⌝.
  Proof.
    iIntros (result more) "[Hs Hm] Horigin Hr".
    iDestruct (ghost_map_lookup with "Hm Horigin") as %Hentry.
    iDestruct (root_live with "Hs Hr") as %Hlive.
    have Hread := linked_read hooks k obj w ref AcquireTarget Hentry Hlive.
    iFrame "Hr". rewrite assoc. iSplitL "Hs Hm"; last done.
    unfold more, result. destruct (weak_target (weak_heap w) obj) as [x|] eqn:Hx; last by iFrame.
    apply weak_target_exact in Hx as [-> Hx].
    iMod (root_acquire _ _ _ _ Hx with "Hs") as "[Hs $]". by iFrame.
  Qed.

  Lemma read_retired γ κ w roots ref k obj :
    weak_store γ κ w roots -∗ weak_origin κ ref k obj -∗ root γ ref -∗ retired γ obj -∗
    ⌜detached model obj w ∧
     read_weak model AcquireTarget ref w (Returned None) w ∧
     read_weak model BorrowTarget ref w (Returned None) w ∧
     legacy_value model None = Some (none_id hooks)⌝.
  Proof.
    iIntros "[Hs Hm] Horigin Hr Hdead".
    iDestruct (ghost_map_lookup with "Hm Horigin") as %Hentry.
    iDestruct (root_live with "Hs Hr") as %Hlive.
    iDestruct (retired_absent with "Hs Hdead") as %[Hgone Hdead].
    iPureIntro. split; first by apply detached_if_dead.
    have Hread := linked_read hooks k obj w ref.
    rewrite /weak_target Hgone in Hread. repeat split; by apply Hread.
  Qed.

  Lemma collect_weak_group γ κ w roots group obj d :
    group !! obj = Some d ->
    outside (λ x, x ∈ roots) group -> no_external_edges (weak_heap w) group ->
    let after := WeakWorld (retire_group (weak_heap w) group) (links w) in
    weak_store γ κ w roots -∗ group_facts γ group ==∗
    weak_store γ κ after roots ∗ retired_facts γ group ∗
      ⌜detached model obj after⌝.
  Proof.
    iIntros (Hmember Hroots Hedges after) "[Hs Hm] Hgroup".
    iMod (collect_group _ _ _ _ Hroots Hedges with "Hs Hgroup") as "[Hs $]".
    iModIntro. iFrame. iPureIntro. by apply (retire_detaches hooks w group obj d).
  Qed.
End Registry.

Module Aliases.
  (* 0 is a class, 1 the target, 2 a listener, 3 a notifying weak
     reference and 4 a callback-free proxy. *)
  Definition hooks : weak_hooks nat unit :=
    {| weak_class := λ _, 0; none_id := 5;
       supports_weak := λ _ x, x = 1; is_callable := λ _ x, x = 2;
       on_create_error := λ _ _ _ _ _ _, False; on_invalid_weak := λ _ _ _ _ _, False |}.

  Definition cls := initial_record 0 (ClassBases []).
  Definition data := initial_record 0 Ordinary.
  Definition base : weak_world nat :=
    WeakWorld (<[2 := Some data]> (<[1 := Some data]> (<[0 := Some cls]> ∅))) ∅.
  Definition linked := register_weak base 3 0 WeakRef 1 (Some 2).
  Definition paired := register_weak linked 4 0 Proxy 1 None.
  Definition victim : gmap nat (object_record nat) := <[1 := data]> ∅.
  Definition promoted : gmultiset nat := ∅ ⊎ {[+ 3 +]} ⊎ {[+ 4 +]} ⊎ {[+ 1 +]}.
  Definition collected := WeakWorld (retire_group (weak_heap paired) victim) (links paired).

  Lemma no_strong_link : no_external_edges (weak_heap paired) victim.
  Proof.
    intros x d y Hx _ Hedge.
    have Hcase : d = cls ∨ d = data ∨ d = weak_record 0 (Some 2).
    { rewrite /object_at /paired /linked /register_weak /base /=
        !lookup_insert_Some lookup_empty in Hx.
      change (d = cls ∨ d = weak_record 0 None ∨ d = weak_record 0 (Some 2)).
      unfold data in Hx. unfold weak_record, initial_record in *. naive_solver. }
    destruct Hcase as [-> | [-> | ->]].
    - destruct Hedge as [[<-|Hbase]|[(key & Hfield)|[Hextra|Htuple]]].
      + done.
      + by inversion Hbase.
      + by rewrite /= lookup_empty in Hfield.
      + by inversion Hextra.
      + by inversion Htuple.
    - apply (weak_edges 0 None) in Hedge as [<-|Hbad]; [done|discriminate].
    - apply weak_edges in Hedge as [<-|[= <-]]; done.
  Qed.

  Example promote_release_notify `{!objectsG Σ nat, !ghost_mapG Σ nat (weak_link nat)} :
    ⊢ |==> ∃ γ κ roots,
      weak_store γ κ (remove_listener collected 3 0) roots ∗
      root γ 3 ∗ root γ 4 ∗ retired γ 1 ∗ job_roots γ κ 1 (3, 2) ∗
      ⌜~outside (λ x, x ∈ promoted) victim ∧
       read_weak (stored_weak hooks) AcquireTarget 3 paired (Returned (Some 1)) paired ∧
       read_weak (stored_weak hooks) AcquireTarget 4 collected (Returned None) collected ∧
       inspect_weak (remove_listener collected 3 0) 3 = Some (WeakEntry WeakRef None None)⌝.
  Proof.
    iMod (new_interpreter_class 0) as (γ) "[Hs Hcls]".
    iDestruct (initial_class_fact with "Hs Hcls") as %Hcls.
    iMod (allocate_initialized _ _ _ 1 0 Ordinary with "Hs") as "[Hs Htarget]"; [done|done|done|].
    iDestruct (initial_class_fact with "Hs Hcls") as %Hcls'.
    iMod (allocate_initialized _ _ _ 2 0 Ordinary with "Hs") as "[Hs Hcb]"; [done|done|done|].
    iMod (new_weak_store with "Hs") as (κ) "Hs".
    iMod (create_weak hooks γ κ base _ 3 WeakRef 1 (Some 2) with "Hs")
      as "(Hs & Hr & #Horigin & Hd & _)".
    { done. }
    { done. }
    { by exists cls, []. }
    { by exists data. }
    { intros cb [= <-]. by exists data. }
    { done. }
    iMod (create_weak hooks γ κ linked _ 4 Proxy 1 None with "Hs")
      as "(Hs & Hp & #Hproxy & _ & _)".
    { done. }
    { done. }
    { by exists cls, []. }
    { by exists data. }
    { intros cb [=]. }
    { done. }
    iMod (acquire_target hooks γ κ paired _ 3 WeakRef 1 with "Hs Horigin Hr")
      as "(Hs & Hr & Hpromoted & %Hread)".
    iDestruct (promotion_blocks_collection γ κ paired _ 1 data victim eq_refl
      with "Hs Hpromoted") as %Hblocked.
    iMod (release_weak_root with "Hs Hpromoted") as "Hs".
    iMod (collect_weak_group hooks γ κ paired _ victim 1 data
      with "Hs [Htarget]") as "(Hs & #Hdead & _)".
    { done. }
    { intros x Hx. destruct (decide (x = 1)) as [->|Hne].
      - rewrite elem_of_multiplicity multiplicity_difference !multiplicity_disj_union
          !multiplicity_singleton_eq !multiplicity_singleton_ne ?multiplicity_empty //= in Hx. lia.
      - by rewrite /victim lookup_insert_ne. }
    { exact no_strong_link. }
    { rewrite /group_facts /victim big_sepM_insert // big_sepM_empty. by iFrame. }
    iDestruct (retired_member _ victim 1 data eq_refl with "Hdead") as "#Hgone".
    iDestruct (read_retired hooks γ κ collected _ 4 Proxy 1 with "Hs Hproxy Hp Hgone")
      as %(_ & Hread' & _).
    iMod (claim_listener γ κ collected _ 3 WeakRef 1 0 2 with "Hs Horigin Hgone Hd")
      as "(Hs & _ & Hjob & %Hstates)".
    iModIntro. iExists γ, κ, _. iFrame "Hs Hr Hp Hgone Hjob". iPureIntro.
    split; first exact Hblocked. naive_solver.
  Qed.
End Aliases.
