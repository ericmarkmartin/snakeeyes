From iris.algebra Require Import auth gset.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Weakrefs WeakStorage CyclicWeakrefs Tracing.
From SnakeEyes.Iris Require Import Ownership Reference WeakStorage.

Definition cyclic_weakΣ (Id : Type) `{Countable Id} : gFunctors :=
  #[weakΣ Id; GFunctor (authR (gsetUR Id))].

Section Registry.
  Context `{Countable Id, !ghost_mapG Σ Id (weak_link Id), !inG Σ (authR (gsetUR Id))}.
  Implicit Types (κ δ : gname) (w : cyclic_weak Id) (ref obj : Id)
    (group : gset Id) (links : gmap Id (weak_link Id)).

  (* The registry can be framed around finalization or tracing. It does
     not itself own the heap or any roots. *)
  Definition all_origins κ links : iProp Σ :=
    ([∗ map] ref ↦ link ∈ links, weak_origin κ ref link.1 link.2)%I.

  Definition cyclic_table κ δ w : iProp Σ :=
    (ghost_map_auth κ 1 (registry w) ∗ all_origins κ (registry w) ∗
      own δ (● disconnected w) ∗ ⌜disconnected w ⊆ dom (registry w)⌝)%I.

  Definition clear_history δ group : iProp Σ := own δ (◯ group).
  Definition was_disconnected δ ref := clear_history δ {[ref]}.

  Global Instance all_origins_persistent κ links : Persistent (all_origins κ links).
  Proof. unfold all_origins. apply _. Qed.
  Global Instance clear_history_persistent δ group : Persistent (clear_history δ group).
  Proof. unfold clear_history. apply _. Qed.
  Global Instance was_disconnected_persistent δ ref : Persistent (was_disconnected δ ref).
  Proof. unfold was_disconnected. apply _. Qed.

  Lemma allocate_cyclic_table w :
    disconnected w ⊆ dom (registry w) -> ⊢ |==> ∃ κ δ, cyclic_table κ δ w.
  Proof.
    iIntros (Hvalid). iMod (ghost_map_alloc (registry w)) as (κ) "[Ha Horigins]".
    iMod (own_alloc (● disconnected w)) as (δ) "Hset"; first by apply auth_auth_valid.
    iExists κ, δ. iFrame. iSplitL; last done.
    rewrite /all_origins. iApply big_sepM_bupd.
    iApply (big_sepM_impl with "Horigins"). iIntros "!#" (ref [k obj] _) "H".
    iApply (ghost_map_elem_persist with "H").
  Qed.

  Lemma cyclic_origin κ δ w ref k obj :
    registry w !! ref = Some (k, obj) -> cyclic_table κ δ w -∗ weak_origin κ ref k obj.
  Proof.
    iIntros (Hlink) "(_ & Horigins & _)". rewrite /all_origins.
    iDestruct (big_sepM_lookup _ _ _ _ Hlink with "Horigins") as "H". done.
  Qed.

  Lemma clear_batch κ δ w group :
    cyclic_table κ δ w ==∗
    cyclic_table κ δ (disconnect w group) ∗ clear_history δ (disconnected (disconnect w group)).
  Proof.
    iIntros "(Ha & Horigins & Hset & %Hvalid)".
    set cleared := disconnected (disconnect w group).
    iMod (own_update _ _ (● cleared ⋅ ◯ cleared) with "Hset") as "[Hset Hhistory]".
    { apply auth_update_alloc, gset_local_update. rewrite /cleared /disconnect /=. set_solver. }
    iModIntro. iFrame. iPureIntro. exact (disconnected_valid w group Hvalid).
  Qed.

  Lemma cleared_member δ group ref :
    ref ∈ group -> clear_history δ group -∗ was_disconnected δ ref.
  Proof.
    iIntros (Href) "H". iApply (own_mono with "H"). apply auth_frag_mono, gset_included. set_solver.
  Qed.

  Lemma history_in_table κ δ w group :
    cyclic_table κ δ w -∗ clear_history δ group -∗ ⌜group ⊆ disconnected w⌝.
  Proof.
    iIntros "(_ & _ & Hset & _) Hhistory".
    iDestruct (own_valid_2 with "Hset Hhistory") as %Hvalid.
    iPureIntro. apply auth_both_valid_discrete in Hvalid as [Hsub _]. by apply gset_included.
  Qed.

  Lemma disconnected_in_table κ δ w ref :
    cyclic_table κ δ w -∗ was_disconnected δ ref -∗ ⌜ref ∈ disconnected w⌝.
  Proof.
    iIntros "Hs Href".
    iDestruct (history_in_table with "Hs Href") as %Hsub. iPureIntro. set_solver.
  Qed.

  Lemma table_replace_heap κ δ w h :
    cyclic_table κ δ w ⊣⊢ cyclic_table κ δ (replace_heap w h).
  Proof. done. Qed.
End Registry.

Section Objects.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id),
    !inG Σ (authR (gsetUR Id))} {E : Type}.
  Variable hooks : weak_hooks Id E.
  Local Notation model := (cyclic_model hooks).
  Implicit Types (γ : object_names) (κ δ : gname) (w : cyclic_weak Id)
    (ref obj : Id) (roots : gmultiset Id).

  (* Disconnection is permanent even when the same target is live in
     the current heap. Both getter variants report absence. *)
  Lemma disconnected_observation γ κ δ w roots ref k obj op :
    cyclic_table κ δ w -∗ object_store γ (cyclic_heap w) roots -∗
    weak_origin κ ref k obj -∗ was_disconnected δ ref -∗ root γ ref -∗
    ⌜read_weak model op ref w (Returned None) w⌝.
  Proof.
    iIntros "Ht Hs Hlink Hclosed Hr".
    iDestruct (disconnected_in_table with "Ht Hclosed") as %Hclosed.
    iDestruct "Ht" as "[Ha _]".
    iDestruct (ghost_map_lookup with "Ha Hlink") as %Hlink.
    iDestruct (root_live with "Hs Hr") as %Hlive.
    iPureIntro. eapply disconnected_read; eassumption.
  Qed.

  Lemma promote_cyclic γ κ δ w roots ref k obj :
    let result := visible_target w ref obj in
    let more := match result with Some x => roots ⊎ {[+ x +]} | None => roots end in
    cyclic_table κ δ w -∗ object_store γ (cyclic_heap w) roots -∗
    weak_origin κ ref k obj -∗ root γ ref ==∗
    cyclic_table κ δ w ∗ object_store γ (cyclic_heap w) more ∗
    root γ ref ∗ indicator_root γ id result ∗
    ⌜read_weak model AcquireTarget ref w (Returned result) w⌝.
  Proof.
    iIntros (result more) "Ht Hs Hlink Hr".
    iAssert ⌜registry w !! ref = Some (k, obj)⌝%I as %Hlink.
    { iDestruct "Ht" as "[Ha _]". iApply (ghost_map_lookup with "Ha Hlink"). }
    iDestruct (root_live with "Hs Hr") as %Hlive.
    have Hread := cyclic_read hooks w ref k obj AcquireTarget Hlink Hlive.
    iFrame "Ht Hr". fold result in Hread. rewrite /more.
    destruct result as [x|] eqn:Hvisible.
    - rewrite /result /visible_target in Hvisible.
      revert Hvisible. case_bool_decide; first discriminate. intros Hvisible.
      apply weak_target_exact in Hvisible as [-> Hobj].
      iMod (root_acquire _ _ _ _ Hobj with "Hs") as "[$ $]". done.
    - by iFrame.
  Qed.

  Lemma allocate_cyclic_weak γ κ δ w roots ref k obj listener :
    cyclic_heap w !! ref = None -> registry w !! ref = None ->
    is_class (cyclic_heap w) (weak_class hooks k) -> live (cyclic_heap w) obj ->
    (forall cb, listener = Some cb -> live (cyclic_heap w) cb) ->
    supports_weak hooks (underlying w) obj ->
    let cls := weak_class hooks k in
    let after := register_cyclic w ref cls k obj listener in
    cyclic_table κ δ w -∗ object_store γ (cyclic_heap w) roots ==∗
    cyclic_table κ δ after ∗ object_store γ (cyclic_heap after) (roots ⊎ {[+ ref +]}) ∗
    root γ ref ∗ weak_origin κ ref k obj ∗ object_fact γ ref 1 (weak_record cls listener) ∗
    ⌜make_weak model k obj listener w (Returned ref) after⌝.
  Proof.
    iIntros (Hfresh Hentry Hclass Hlive Hcb Hsupported cls after)
      "(Ha & Horigins & Hset & %Hvalid) Hs".
    iMod (create_weak hooks γ κ (underlying w) roots ref k obj listener
      Hfresh Hentry Hclass Hlive Hcb Hsupported with "[$Hs $Ha]")
      as "([Hs Ha] & Hr & #Horigin & Hd & %Hcreate)".
    have Hnew : ref ∉ disconnected w.
    { intros Hclosed. specialize (Hvalid _ Hclosed). apply elem_of_dom in Hvalid as [v Hv].
      congruence. }
    iModIntro. iFrame "Horigin Hs Hr Hd".
    iSplit; last by iPureIntro; apply cyclic_creation.
    rewrite /cyclic_table /after /register_cyclic /registry /=.
    iFrame. iSplit.
    - rewrite /all_origins big_sepM_insert //. by iFrame "Horigin".
    - iPureIntro. rewrite dom_insert_L. unfold registry in Hvalid. set_solver.
  Qed.
End Objects.
