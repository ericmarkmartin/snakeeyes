From iris.algebra Require Import auth gset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Tracing Weakrefs WeakStorage CyclicWeakrefs Finalizers.
From SnakeEyes.Iris Require Import Ownership Collection Tracing GraphBootstrap WeakStorage
  CyclicWeakrefs CyclicNotifications CyclicFinalization Finalizers Resurrection ResurrectionCycle
  MethodTruth.

(* In the two-object cycle of Iris.Collection, 1 has a finalizer.
   Reference 3 to object 1 has a listener represented by 0. The
   listener returns its argument. The finalizer then retains 1 and
   raises. Reference 4 is made before the silent second pass. *)
Definition cycle_hooks : weak_hooks nat unit := {|
  weak_class := λ _, 0; none_id := 5;
  supports_weak := λ _ x, x = 1; is_callable := λ _ x, x = 0;
  on_create_error := λ _ _ _ _ _ _, False;
  on_invalid_weak := λ _ _ _ _ _, False
|}.

Definition echo_callback : cleanup_model (cyclic_weak nat) nat unit := {|
  weak := cyclic_model cycle_hooks;
  detach := λ _ _ _ _, False;
  notify := λ cb ref w out after, cb = 0 /\ out = Returned ref /\ after = w;
  drop_result := λ _ w after, after = w;
  unraisable := λ _ _ _ _, False;
  release_roots := λ _ w after, after = w
|}.

Definition no_links := CyclicWeak (WeakWorld Cycle.heap ∅) ∅.
Definition no_roots := FinalizerWorld Cycle.heap ∅ ∅.
Definition original_link := register_cyclic no_links 3 0 WeakRef 1 (Some 0).
Definition with_original := add_weak no_roots 3 0 (Some 0).
Definition first_clear := disconnect original_link (garbage original_link (roots with_original)).
Definition before_rescue := register with_original 1.
Definition after_rescue := start before_rescue 1.
Definition with_fresh := add_weak after_rescue 4 0 None.
Definition fresh_link := register_cyclic (current_weak first_clear after_rescue) 4 0 WeakRef 1 None.
Definition last_view := current_weak (final_clear fresh_link with_fresh) (retire with_fresh).

Lemma original_scheduled :
  scheduled true original_link (garbage original_link (roots with_original)) [(3,0)].
Proof.
  have Hschedule := schedule_exists true original_link (garbage original_link (roots with_original)).
  have Hjobs : map_to_list (selected_callbacks true original_link
    (garbage original_link (roots with_original))) = [(3,0)] by vm_compute.
  by rewrite Hjobs in Hschedule.
Qed.

Lemma first_cleared : 3 ∈ disconnected first_clear.
Proof. exact (proj1 (scheduled_once _ _ _ _ 3 0 original_scheduled (ltac:(by left)))). Qed.

Lemma last_ready : ready with_fresh.
Proof.
  intros x Hx. rewrite /armed /with_fresh /add_weak /after_rescue /start
    /before_rescue /register /= insert_insert_eq lookup_insert_Some lookup_empty in Hx.
  naive_solver.
Qed.

Lemma fresh_visible : visible_target last_view 4 1 = Some 1.
Proof. vm_compute. reflexivity. Qed.

Lemma listener_intact :
  inspect_cyclic last_view 3 = Some (WeakEntry WeakRef None (Some 0)) /\
  inspect_cyclic last_view 4 = Some (WeakEntry WeakRef (Some 1) None).
Proof. vm_compute. by split. Qed.

Section Resources.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (weak_link nat), !inG Σ (authR (gsetUR nat)),
    !ghost_mapG Σ nat bool, !ghost_varG Σ (option nat)}.
  Implicit Types (γ : object_names) (κ δ φ : gname).

  (* The listener returns the weak reference itself. An extra owned
     root survives independently until its result is discarded. *)
  Lemma echo_weak_reference γ κ δ :
    cyclic_table κ δ first_clear -∗
    object_store γ (cyclic_heap first_clear) (with_callbacks (roots with_original) [(3,0)]) -∗
    pending_callback γ κ δ (3,0) ==∗
    cyclic_table κ δ first_clear ∗ object_store γ (cyclic_heap first_clear) (roots with_original) ∗
    ⌜cyclic_delivery echo_callback [(3,0)] first_clear first_clear⌝.
  Proof.
    iIntros "Ht Hs ((%k & %obj & #Horigin) & #Hclosed & Hr & Hcb)".
    iDestruct (disconnected_in_table with "Ht Hclosed") as %Hclosed.
    iAssert ⌜registry first_clear !! 3 = Some (k,obj)⌝%I as %Hlink.
    { iDestruct "Ht" as "[Ha _]". iApply (ghost_map_lookup with "Ha Horigin"). }
    iDestruct (root_live with "Hs Hr") as %[d Hd].
    iMod (root_duplicate with "Hs Hr") as "(Hs & Hr & Hresult)".
    iMod (release_added with "Hs Hresult") as "Hs".
    iMod (release_callback γ κ δ _ (roots with_original) 3 0 with "Hs [Hr Hcb]") as "Hs".
    { iFrame "Hclosed Hr Hcb". iExists k, obj. done. }
    iModIntro. iFrame. iPureIntro.
    eapply CyclicNext with (out := Returned 3) (mid := first_clear)
      (resumed := first_clear) (next := first_clear); try done.
    - eexists. split; first exact (disconnected_view _ _ _ _ _ Hlink Hd Hclosed). done.
    - constructor.
  Qed.

  Lemma first_pass γ κ δ φ :
    cyclic_table κ δ original_link -∗ finalizer_store γ φ before_rescue ==∗
    cyclic_table κ δ first_clear ∗ finalizer_store γ φ before_rescue ∗
    was_disconnected δ 3 ∗ ⌜cyclic_delivery echo_callback [(3,0)] first_clear first_clear⌝.
  Proof.
    iIntros "Ht ([Hs Hfacts] & Hflags & %Harmed)".
    iMod (clear_and_hold γ κ δ original_link (roots with_original) [(3,0)] original_scheduled
      with "Ht Hs") as "(Ht & #Hhistory & Hs & Hjobs)".
    iDestruct (cleared_member _ _ _ first_cleared with "Hhistory") as "#Hcleared".
    iDestruct "Hjobs" as "[Hjob _]".
    iMod (echo_weak_reference with "Ht Hs Hjob") as "(Ht & Hs & %Hdelivery)".
    iModIntro. iFrame "Hcleared". by iFrame.
  Qed.

  Lemma compare_references γ κ δ φ :
    cyclic_table κ δ last_view -∗ finalizer_store γ φ (retire with_fresh) -∗
    weak_origin κ 3 WeakRef 1 -∗ was_disconnected δ 3 -∗ weak_origin κ 4 WeakRef 1 -∗
    root γ 3 -∗ root γ 4 ==∗
    cyclic_table κ δ last_view ∗ finalizer_store γ φ (retire with_fresh) ∗
    root γ 3 ∗ root γ 4 ∗
    ⌜read_weak (cyclic_model cycle_hooks) AcquireTarget 3 last_view (Returned None) last_view /\
     read_weak (cyclic_model cycle_hooks) AcquireTarget 4 last_view (Returned (Some 1)) last_view /\
     live (cyclic_heap last_view) 1⌝.
  Proof.
    iIntros "Ht ([Hs Hfacts] & Hflags & %Harmed) #Hold #Hclosed #Hnew H3 H4".
    iDestruct (disconnected_observation cycle_hooks γ κ δ last_view _ 3 WeakRef 1 AcquireTarget
      with "Ht Hs Hold Hclosed H3") as %Habsent.
    iMod (promote_cyclic cycle_hooks γ κ δ last_view _ 4 WeakRef 1 with "Ht Hs Hnew H4") as "H".
    iEval (rewrite fresh_visible) in "H".
    iDestruct "H" as "(Ht & Hs & H4 & Hextra & %Hpresent)".
    iDestruct (root_live with "Hs Hextra") as %Hlive.
    iMod (release_added with "Hs Hextra") as "Hs".
    iModIntro. by iFrame.
  Qed.

  Example weak_resurrection :
    ⊢ |==> ∃ γ κ δ φ,
      cyclic_table κ δ last_view ∗ finalizer_store γ φ (retire with_fresh) ∗
      root γ 1 ∗ root γ 3 ∗ root γ 4 ∗ finalized φ 1 ∗ was_disconnected δ 3 ∗
      ⌜cyclic_delivery echo_callback [(3,0)] first_clear first_clear /\
        finalize_one raising 1 before_rescue after_rescue /\
        scheduled false (current_weak fresh_link with_fresh) (dom (reclaimed with_fresh)) [] /\
        read_weak (cyclic_model cycle_hooks) AcquireTarget 3 last_view (Returned None) last_view /\
        read_weak (cyclic_model cycle_hooks) AcquireTarget 4 last_view (Returned (Some 1)) last_view /\
        live (cyclic_heap last_view) 1⌝.
  Proof.
    iMod (bootstrap_graph Cycle.heap ∅ cycle_valid) as (γ) "(Hs & _ & _)".
    { intros x. by rewrite gmultiset_elem_of_empty. }
    iMod (allocate_registry with "Hs") as (φ) "Hs".
    iMod (allocate_cyclic_table no_links) as (κ δ) "Ht".
    { apply empty_subseteq. }
    iMod (weak_during_finalization cycle_hooks γ κ δ φ no_links no_roots 3 WeakRef 1 (Some 0)
      with "Ht Hs") as "(Ht & Hs & H3 & #Hold & _)".
    { done. }
    { done. }
    { by exists Cycle.cls, []. }
    { by exists (Cycle.points_to 2). }
    { intros cb [= <-]. by exists Cycle.cls. }
    { done. }
    iMod (arm_finalizer γ φ with_original 1 with "Hs") as "Hs";
      [done|by exists (Cycle.points_to 2)|].
    iMod (first_pass with "Ht Hs") as "(Ht & Hs & #Hclosed & %Hdelivery)".
    iMod (ghost_var_alloc (None : option nat)) as (err) "Hslot".
    iMod (resurrect_once γ φ err before_rescue 1 None with "Hs Hslot []")
      as "(H1 & Hs & #Hfinalized & _ & _ & %Hrescue)"; first done.
    { done. }
    iMod (weak_during_finalization cycle_hooks γ κ δ φ first_clear after_rescue 4 WeakRef 1 None
      with "Ht Hs") as "(Ht & Hs & H4 & #Hnew & _)".
    { done. }
    { done. }
    { by exists Cycle.cls, []. }
    { by exists (Cycle.points_to 2). }
    { by intros cb [=]. }
    { done. }
    iMod (silent_weak_sweep γ κ δ φ fresh_link with_fresh last_ready with "Ht Hs")
      as "(Ht & _ & Hs & _ & %Hsilent)".
    iMod (compare_references with "Ht Hs Hold Hclosed Hnew H3 H4") as "(Ht & Hs & H3 & H4 & %Hreads)".
    iModIntro. iExists γ, κ, δ, φ. iFrame "Hfinalized Hclosed". by iFrame.
  Qed.
End Resources.


(* If only the reference itself is unreachable, it is disconnected
   too, and its callback is not scheduled. *)
Example unreachable_reference :
  let group := garbage original_link {[+ 1 +]} in
  let after := disconnect original_link group in
  weak_target (cyclic_heap after) 1 = Some 1 /\
  visible_target after 3 1 = None /\
  selected_callbacks true original_link group !! 3 = None.
Proof. vm_compute. by repeat split. Qed.

(* If a new listener appears but the referent is still unreachable,
   the second pass clears it without dispatch. The same selection with
   callbacks enabled would have called the new listener exactly once. *)
Example silent_new_listener :
  let fresh := register_cyclic first_clear 4 0 WeakRef 1 (Some 0) in
  let group := garbage fresh ({[+ 3 +]} ⊎ {[+ 4 +]}) in
  let after := disconnect fresh group in
  selected_callbacks true fresh group !! 3 = None /\
  selected_callbacks true fresh group !! 4 = Some 0 /\
  selected_callbacks false fresh group !! 4 = None /\
  visible_target after 4 1 = None.
Proof. vm_compute. by repeat split. Qed.
