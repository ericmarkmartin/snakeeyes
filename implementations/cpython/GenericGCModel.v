From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ObjectInit.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import GCType GCTrackFrame GCTrack NoMemoryGuard
  ReserveState ReservePool ReserveHeap ReserveRemainder ReserveLink
  InitGraph GenericGCStorage GenericClass.

Local Open Scope list_scope.

Record tracked_world := TrackedWorld {
  instances : instance_world;
  collector : collector_state
}.

Definition registered p w :=
  InstanceWorld (live_objects w) (object_sizes w)
    (ReserveWorld (free_errors (error_pool w)) (tracked_objects (error_pool w) ++ [p])).

Definition tracked_allocation cls n w p :=
  TrackedWorld (registered p (with_instance cls n (instances w) p)) (after_link (collector w)).

Definition tracked_failure w := TrackedWorld (with_failure (instances w)) (collector w).

(* These classes require a GC preheader and cannot be initialized by
   the public raw-block API. A successful call appends a new member of
   generation zero as well as installing an object-table row. *)
Definition tracked_model (profile : loc -> option instance_layout) interp :
    init_model tracked_world loc loc :=
  let m := instance_model profile interp in
  {| layout_at := λ w, layout_at m (instances w);
     raw_ok := λ _ _, False;
     fresh_id := λ w, fresh_id m (instances w);
     has_header := λ w, has_header m (instances w);
     initialize := λ cls n w p after, after = tracked_allocation cls n w p;
     no_memory := λ w ex after,
       ex = selected_error interp (error_pool (instances w)) ∧ after = tracked_failure w;
     default_allocator := λ _ _, true;
     invoke_alloc := λ _ _ _ _ _, False |}.

Definition inner_profile (profile : loc -> option instance_layout) cls := body_layout <$> profile cls.

Section Model.
  Context `{!refinedcG Σ, !objectsG Σ loc}.
  Variable γ : object_names.
  Variable profile : loc -> option instance_layout.
  Variable slot : loc.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Variable collecting word : Z -> iProp Σ.
  Local Notation runtime := (instance_runtime γ e c d t interp error_class mt).

  Definition tracked_class := allocation_class γ profile slot gc_layout plain_gc_flags.

  Definition tracked_runtime w err :=
    (runtime (instances w) err ∗ allocation_controls interp collecting word (collector w))%I.

  Lemma wp_register_instance track p w :
    track_entries c track -∗ runtime w None -∗ gc_fresh p -∗
    WP call_ptr track p {{ _, runtime (registered p w) None }}.
  Proof.
    iIntros "Hentries [Htable Hheap] Hfresh".
    iDestruct (open_generation with "Hheap") as "(Hctx & Hlist & Hback)".
    iPoseProof (wp_track_append with "Hentries Hctx Hlist Hfresh") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[Hctx Hlist]".
    rewrite /instance_runtime /registered /=. iFrame "Htable".
    by iApply ("Hback" with "Hctx Hlist").
  Qed.
End Model.
