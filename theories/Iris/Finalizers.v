From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing Result Finalizers.
Require SnakeEyes.Runtime.GC.
From SnakeEyes.Iris Require Import Ownership Collection Tracing Contract Reference.

Section Registry.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id bool}.
  Implicit Types (γ : object_names) (κ : gname) (w after : finalizer_world Id)
    (flags : gmap Id bool) (x : Id).

  Definition finalized κ x : iProp Σ := (x ↪[κ]□ true)%I.
  Global Instance finalized_persistent κ x : Persistent (finalized κ x).
  Proof. apply _. Qed.

  Definition flag κ x (done : bool) : iProp Σ :=
    (if done then finalized κ x else x ↪[κ] false)%I.

  Definition table κ flags : iProp Σ :=
    (ghost_map_auth κ 1 flags ∗ [∗ map] x ↦ done ∈ flags, flag κ x done)%I.

  Definition finalizer_store γ κ w : iProp Σ :=
    (tracing_state γ (graph w) (roots w) ∗ table κ (finalizers w) ∗
      ⌜forall x, armed w x -> live (graph w) x⌝)%I.

  Definition history κ flags : iProp Σ :=
    ([∗ map] x ↦ done ∈ flags, if (done : bool) then finalized κ x else True)%I.
  Global Instance history_persistent κ flags : Persistent (history κ flags).
  Proof. rewrite /history. apply big_sepM_persistent. intros x []; apply _. Qed.

  Lemma snapshot γ κ w :
    finalizer_store γ κ w -∗ history κ (finalizers w).
  Proof.
    iIntros "(_ & [_ Hflags] & _)". iApply (big_sepM_impl with "Hflags").
    iIntros "!#" (x done _) "H". by destruct done.
  Qed.

  Lemma called_in_store γ κ w x :
    finalizer_store γ κ w -∗ finalized κ x -∗ ⌜called w x⌝.
  Proof.
    iIntros "(_ & [Htable _] & _) Hdone". iApply (ghost_map_lookup with "Htable Hdone").
  Qed.

  Lemma history_preserved γ κ w after :
    history κ (finalizers w) -∗ finalizer_store γ κ after -∗ ⌜remembered w after⌝.
  Proof.
    iIntros "Hhistory Hs" (x Hx).
    iDestruct (big_sepM_lookup _ _ _ _ Hx with "Hhistory") as "Hx".
    iApply (called_in_store with "Hs Hx").
  Qed.

  Lemma no_repeat γ κ w x :
    finalizer_store γ κ w -∗ finalized κ x -∗ ⌜~armed w x⌝.
  Proof.
    iIntros "Hs Hx". iDestruct (called_in_store with "Hs Hx") as %Hcalled.
    iPureIntro. by apply already_called.
  Qed.

  Lemma world_valid γ κ w :
    finalizer_store γ κ w -∗ ⌜valid_world w⌝.
  Proof.
    iIntros "([Hs _] & _ & %Hlive)". iDestruct (trace_valid with "Hs") as %[Hheap Hroot].
    done.
  Qed.

  Lemma allocate_registry γ h rs :
    tracing_state γ h rs ==∗ ∃ κ, finalizer_store γ κ (FinalizerWorld h rs ∅).
  Proof.
    iIntros "Hs". iMod (ghost_map_alloc_empty (K:=Id) (V:=bool)) as (κ) "Htable".
    iModIntro. iExists κ. rewrite /finalizer_store /table /= big_sepM_empty. iFrame.
    iPureIntro. by intros x.
  Qed.

  Lemma arm_finalizer γ κ w x :
    finalizers w !! x = None -> live (graph w) x ->
    finalizer_store γ κ w ==∗ finalizer_store γ κ (register w x).
  Proof.
    iIntros (Hfresh Hx) "(Hs & [Htable Hflags] & %Hlive)".
    iMod (ghost_map_insert x false Hfresh with "Htable") as "[Htable Hx]".
    iModIntro. rewrite /finalizer_store /table /register /= big_sepM_insert //.
    iFrame. iPureIntro. intros y. rewrite /armed /= lookup_insert_Some.
    intros [[<- _]|[_ Hy]]; first done. by apply Hlive.
  Qed.

  Lemma begin_callback γ κ w x :
    armed w x -> finalizer_store γ κ w ==∗
    finalizer_store γ κ (start w x) ∗ finalized κ x ∗ root γ x.
  Proof.
    iIntros (Harmed) "([Hs Hfacts] & [Htable Hflags] & %Hlive)".
    iDestruct (big_sepM_insert_acc _ _ _ _ Harmed with "Hflags") as "[Hx Hreplace]".
    iMod (ghost_map_update true with "Htable Hx") as "[Htable Hdone]".
    iMod (ghost_map_elem_persist with "Hdone") as "#Hdone".
    iPoseProof ("Hreplace" $! true with "Hdone") as "Hflags".
    iMod (root_acquire _ _ _ _ (Hlive x Harmed) with "Hs") as "[Hs Hroot]".
    iModIntro. rewrite /finalizer_store /tracing_state /table /start /=.
    iFrame "Hdone". iFrame. iPureIntro. intros y. rewrite /armed /= lookup_insert_Some.
    intros [[_ Hbad]|[_ Hy]]; first discriminate. by apply Hlive.
  Qed.

  Lemma callback_protected γ κ w x :
    finalizer_store γ κ w -∗ finalized κ x -∗ root γ x -∗ ⌜protected w x⌝.
  Proof.
    iIntros "Hs Hmark Hroot". iDestruct (called_in_store with "Hs Hmark") as %Hdone.
    iDestruct "Hs" as "([Hs _] & _)". iDestruct (root_present with "Hs Hroot") as %Hx.
    done.
  Qed.

  Lemma end_callback γ κ w x :
    finalizer_store γ κ w -∗ root γ x ==∗ finalizer_store γ κ (finish w x).
  Proof.
    iIntros "([Hs Hfacts] & Htable & %Hlive) Hroot".
    iMod (root_release with "Hs Hroot") as "Hs". iModIntro.
    rewrite /finalizer_store /tracing_state /finish /=. by iFrame.
  Qed.

  Lemma finish_collection γ κ w :
    ready w -> finalizer_store γ κ w ==∗
    finalizer_store γ κ (retire w) ∗ retired_facts γ (reclaimed w).
  Proof.
    iIntros (Hready) "Hs". iDestruct (world_valid with "Hs") as %Hvalid.
    iDestruct "Hs" as "(Hgraph & Htable & _)".
    iMod (trace_sweep with "Hgraph") as "(Hgraph & Hdead & _)".
    iModIntro. iFrame. iPureIntro. exact (proj2 (proj2 (retirement_valid _ Hvalid Hready))).
  Qed.

  Context {E : Type}.
  Variable ops : finalizer_ops Id E.

  Lemma complete_pass γ κ w after xs :
    pass ops xs w after -> ready after ->
    finalizer_store γ κ after ==∗
    finalizer_store γ κ (retire after) ∗ retired_facts γ (reclaimed after) ∗
    ⌜NoDup xs /\ GC.collect (traced_cycle ops) (GC.GCState true false w)
      (Z.of_nat (size (reclaimed after))) (GC.GCState true false (retire after))⌝.
  Proof.
    iIntros (Hpass Hready) "Hs". iMod (finish_collection _ _ _ Hready with "Hs") as "[$ $]".
    iModIntro. iPureIntro. split; first exact (proj1 (pass_once _ _ _ _ Hpass)).
    by eapply pass_collect.
  Qed.
End Registry.
