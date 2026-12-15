From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Objects ObjectInit.
From SnakeEyes.Iris Require Import Ownership ObjectInit.
From SnakeEyes.CPython Require Import Increment CountWord ReferenceCounts FreshStorage
  GCReference GCHeader GCTrackFrame NoMemoryGuard ReserveState ReservePool ReserveHeap
  InitFrame InitVar InitStorage InitApi InitCounts.

Record instance_world := InstanceWorld {
  live_objects : object_heap loc;
  object_sizes : gmap loc (option Z);
  error_pool : reserve_world
}.

Definition with_instance cls n w p :=
  InstanceWorld (<[p := Some (bare_instance cls)]> (live_objects w))
    (<[p := n]> (object_sizes w)) (error_pool w).

Definition with_failure w :=
  InstanceWorld (live_objects w) (object_sizes w) (consume_reserve (error_pool w)).

(* The profile lists only ready classes with ordinary headers and the
   stock allocation protocol. Their layout stays fixed during init. *)
Definition instance_model (profile : loc -> option instance_layout) interp :
    init_model instance_world loc loc :=
  {| layout_at := λ _ cls l, profile cls = Some l;
     raw_ok := λ w cls, is_class (live_objects w) cls;
     fresh_id := λ w p, live_objects w !! p = None;
     has_header := λ w p cls n,
       object_at (live_objects w) p (bare_instance cls) ∧ object_sizes w !! p = Some n;
     initialize := λ cls n w p after, after = with_instance cls n w p;
     no_memory := λ w ex after,
       ex = selected_error interp (error_pool w) ∧ after = with_failure w;
     default_allocator := λ _ _, true;
     invoke_alloc := λ _ _ _ _ _, False |}.

Section Graph.
  Context `{!refinedcG Σ, !objectsG Σ loc}.
  Variable γ : object_names.
  Variable profile : loc -> option instance_layout.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Local Notation ptr := (λ p : loc, p).
  Local Notation counts := (physical_counts ptr (λ _ _, 0%nat)).
  Local Notation heap := (reserve_heap e c d t interp error_class mt).
  Local Notation m := (instance_model profile interp).

  Definition instance_table h : iProp Σ :=
    (⌜∀ x, h !! x ≠ Some None⌝ ∗ ∃ roots, object_store γ h roots ∗ counts h roots)%I.

  Definition instance_runtime w err : iProp Σ :=
    (instance_table (live_objects w) ∗ heap (error_pool w) err)%I.

  Definition instance_owner p x cls (_ : instance_layout) (n : option Z) data : iProp Σ :=
    (⌜p = x⌝ ∗ root γ x ∗ object_fact γ x 1 (bare_instance cls) ∗
     type_word p cls ∗ upper_half p ∗ (if n is Some k then size_word p k else emp) ∗
     instance_bytes token p n data)%I.

  Lemma reserve_tracer w err :
    heap w err -∗ tracer_disabled (reserve_runtime d) ∗
      (tracer_disabled (reserve_runtime d) -∗ heap w err).
  Proof.
    iIntros "(Hclass & Hpending & Hthread & Hhead & Hnum & Hfree &
      Htype & Hcount & Htrace & Hgen & Hlist)".
    iFrame "Htrace". iIntros "Htrace". iFrame "Hclass Hpending".
    rewrite /reserve_store. by iFrame.
  Qed.

  Theorem init_graph a :
    runtime_global (header_code a) = reserve_runtime d ->
    ⊢ init_access m instance_runtime (counted_receiver γ ptr) instance_owner token a.
  Proof.
    intros Hrt. iIntros "!>" (h cls w l n [_ [Hcls _]]) "[-> Hreceiver] [[%Hlive Htable] Hpool]".
    iDestruct "Htable" as (roots) "[Hstore Hcounts]".
    iAssert (⌜heap_closed (live_objects w) ∧ (∀ y, y ∈ roots -> live (live_objects w) y)⌝)%I
      as %[Hclosed Hroots].
    { iDestruct "Hstore" as "(% & % & _)". done. }
    iDestruct (expose_count _ _ _ _ cls (live_class _ _ Hcls) with "Hcounts")
      as (refs _) "[Hcls Hclose]".
    iDestruct (reserve_tracer with "Hpool") as "[Htrace Hpool]".
    rewrite Hrt. iExists refs. iFrame "Hcls Htrace".
    iIntros (p data) "Hcls Htrace (Htype & Hnew & Hupper & Hsize) Hbytes".
    iSpecialize ("Hclose" with "Hcls"). iSpecialize ("Hpool" with "Htrace").
    iDestruct (fresh_address _ _ _ p Hlive with "Hclose Hnew") as %Hfresh.
    iPoseProof (instance_counts _ _ _ _ Hclosed Hroots Hfresh Hcls with "Hclose Hnew") as "Hafter".
    iMod (install_instance _ _ _ _ _ Hfresh Hcls with "Hstore") as "(Hstore & Hfact & Hroot)".
    iModIntro. iSplitL "Hreceiver"; first by iFrame.
    iExists p, (with_instance cls n w p). iSplit.
    - iPureIntro. rewrite /installed /instance_model /with_instance /= /object_at
        !lookup_insert_eq. done.
    - iSplitL "Htype Hupper Hsize Hbytes Hfact Hroot"; first by rewrite /instance_owner; iFrame.
      rewrite /instance_runtime /instance_table /=. iFrame. iPureIntro.
      intros x. destruct (decide (x = p)) as [->|Hne].
      + by rewrite lookup_insert_eq.
      + rewrite lookup_insert_ne; last congruence. apply Hlive.
  Qed.
End Graph.
