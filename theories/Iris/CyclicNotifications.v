From iris.algebra Require Import auth gset.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Weakrefs WeakStorage CyclicWeakrefs Tracing.
From SnakeEyes.Iris Require Import Ownership Reference Contract Tracing WeakStorage WeakCleanup
  CyclicWeakrefs MethodTruth.

Section Pending.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id),
    !inG Σ (authR (gsetUR Id))}.
  Implicit Types (γ : object_names) (κ δ : gname) (w : cyclic_weak Id)
    (roots : gmultiset Id) (jobs : list (Id * Id)).

  Definition pending_callback γ κ δ (job : Id * Id) : iProp Σ :=
    ((∃ k obj, weak_origin κ job.1 k obj) ∗ was_disconnected δ job.1 ∗
      root γ job.1 ∗ root γ job.2)%I.

  Definition callback_batch γ κ δ jobs : iProp Σ :=
    ([∗ list] job ∈ jobs, pending_callback γ κ δ job)%I.

  Fixpoint with_callbacks roots (jobs : list (Id * Id)) :=
    match jobs with
    | [] => roots
    | (ref, cb) :: rest => with_callbacks roots rest ⊎ {[+ ref +]} ⊎ {[+ cb +]}
    end.

  Lemma hold_callbacks γ κ δ w roots jobs :
    (forall ref cb, (ref,cb) ∈ jobs ->
       live (cyclic_heap w) ref /\ live (cyclic_heap w) cb /\ ref ∈ disconnected w /\
       exists k obj, registry w !! ref = Some (k,obj)) ->
    all_origins κ (registry w) -∗ clear_history δ (disconnected w) -∗
    object_store γ (cyclic_heap w) roots ==∗
    object_store γ (cyclic_heap w) (with_callbacks roots jobs) ∗ callback_batch γ κ δ jobs.
  Proof.
    induction jobs as [|[ref cb] tail IH]; iIntros (Hjobs) "#Horigins #Hhistory Hs".
    - iModIntro. iFrame. by rewrite /callback_batch big_sepL_nil.
    - destruct (Hjobs ref cb (ltac:(by left))) as (Hr & Hcb & Hclosed & k & obj & Hlink).
      iMod (IH with "Horigins Hhistory Hs") as "[Hs Htail]".
      { intros ref' cb' Hjob. apply Hjobs. by right. }
      iMod (root_acquire _ _ _ ref Hr with "Hs") as "[Hs Hr]".
      iMod (root_acquire _ _ _ cb Hcb with "Hs") as "[Hs Hcb]".
      iDestruct (cleared_member _ _ _ Hclosed with "Hhistory") as "#Hclosed".
      iDestruct (big_sepM_lookup _ _ _ _ Hlink with "Horigins") as "#Horigin".
      iModIntro. rewrite /callback_batch big_sepL_cons. iFrame "Hs Htail Hr Hcb Hclosed".
      iExists k, obj. done.
  Qed.

  (* The root multiset in the selection predicate is the one from
     before holding the batch. No job is dispatched until the whole
     disconnected set has been published. *)
  Lemma clear_and_hold γ κ δ w roots jobs :
    let group := garbage w roots in
    let after := disconnect w group in
    scheduled true w group jobs ->
    cyclic_table κ δ w -∗ object_store γ (cyclic_heap w) roots ==∗
    cyclic_table κ δ after ∗ clear_history δ (disconnected after) ∗
    object_store γ (cyclic_heap after) (with_callbacks roots jobs) ∗ callback_batch γ κ δ jobs.
  Proof.
    iIntros (group after Hschedule) "Ht Hs".
    iDestruct (trace_valid with "Hs") as %[Hheap Hroots].
    iMod (clear_batch _ _ _ group with "Ht") as "[Ht #Hhistory]".
    iDestruct "Ht" as "(Ha & #Horigins & Hset & %Hvalid)".
    iMod (hold_callbacks γ κ δ after roots jobs with "Horigins Hhistory Hs") as "[Hs Hjobs]".
    { intros ref cb Hjob.
      destruct (scheduled_survive w roots true jobs ref cb Hheap Hroots Hschedule Hjob)
        as [Hr Hcb].
      have Hlive : forall x, x ∈ mark (cyclic_heap w) roots -> live (cyclic_heap w) x.
      { intros x Hx. apply (reachable_live _ _ _ Hheap Hroots).
        apply (proj1 (mark_exact _ _ Hheap Hroots _)). done. }
      split; first exact (Hlive ref Hr). split; first exact (Hlive cb Hcb).
      split; first exact (proj1 (scheduled_once _ _ _ _ _ _ Hschedule Hjob)).
      apply (proj2 Hschedule ref cb), callback_selected in Hjob as [_ (k & obj & d & Hlink & _)].
      by exists k, obj. }
    iModIntro. iFrame "Horigins Hhistory". by iFrame.
  Qed.

  Lemma release_callback γ κ δ h roots ref cb :
    object_store γ h (roots ⊎ {[+ ref +]} ⊎ {[+ cb +]}) -∗
    pending_callback γ κ δ (ref, cb) ==∗ object_store γ h roots.
  Proof.
    iIntros "Hs (_ & _ & Hr & Hcb)".
    iMod (release_added with "Hs Hcb") as "Hs". iApply (release_added with "Hs Hr").
  Qed.

  Lemma clear_silently κ δ w roots :
    let group := garbage w roots in
    cyclic_table κ δ w ==∗ cyclic_table κ δ (disconnect w group) ∗
      clear_history δ (disconnected (disconnect w group)) ∗ ⌜scheduled false w group []⌝.
  Proof.
    iIntros (group) "Ht". iMod (clear_batch _ _ _ group with "Ht") as "[$ $]".
    iModIntro. iPureIntro. by apply silent_schedule.
  Qed.
End Pending.


Section Delivery.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id),
    !inG Σ (authR (gsetUR Id))} {E : Type}.
  Variable model : cleanup_model (cyclic_weak Id) Id E.
  Hypothesis Hview : forall w ref, weak_view (weak model) w ref = inspect_cyclic w ref.
  Variable γ : object_names.
  Variable κ δ : gname.
  Variable ex : E -> Id.
  Variable rest : cyclic_weak Id -> option E -> iProp Σ.
  Variable invoke : binding Σ (Id * Id) (api_result Id E).
  Variable discard : binding Σ Id unit.
  Variable report : binding Σ (option Id) unit.
  Variable release : binding Σ (Id * Id) unit.

  Definition cyclic_runtime w err : iProp Σ :=
    (∃ roots, cyclic_table κ δ w ∗ object_store γ (cyclic_heap w) roots ∗
       indicator_root γ ex err ∗ rest w err)%I.

  Lemma job_is_dead w err ref cb :
    cyclic_runtime w err -∗ pending_callback γ κ δ (ref,cb) -∗ ⌜dead model w ref⌝.
  Proof.
    iIntros "Hw Hjob".
    iDestruct "Hw" as (roots) "(Ht & Hs & _)".
    iDestruct "Hjob" as "((%k & %obj & Horigin) & Hclosed & Hr & _)".
    iDestruct (disconnected_in_table with "Ht Hclosed") as %Hclosed.
    iDestruct "Ht" as "[Ha _]". iDestruct (ghost_map_lookup with "Ha Horigin") as %Hlink.
    iDestruct (root_live with "Hs Hr") as %[d Hd]. iPureIntro.
    rewrite /dead. eexists. split; first by rewrite Hview (disconnected_view _ _ _ _ _ Hlink Hd Hclosed).
    done.
  Qed.

  Definition cyclic_notify_spec : iProp Σ :=
    (□ ∀ ref cb w, ⌜dead model w ref⌝ -∗ root γ ref -∗ root γ cb -∗ cyclic_runtime w None -∗
      run invoke (cb,ref) (λ out, ∃ after, ⌜notify model cb ref w out after⌝ ∗
        root γ ref ∗ root γ cb ∗ callback_refs γ out ∗
        cyclic_runtime after (pending_error out)))%I.

  Definition cyclic_discard_spec : iProp Σ :=
    (□ ∀ value w, root γ value -∗ cyclic_runtime w None -∗
      run discard value (λ _, ∃ after, ⌜drop_result model value w after⌝ ∗
        cyclic_runtime after None))%I.

  Definition cyclic_report_spec : iProp Σ :=
    (□ ∀ cb e w, root γ cb -∗ cyclic_runtime w (Some e) -∗
      run report (Some cb) (λ _, ∃ after, ⌜unraisable model (Some cb) e w after⌝ ∗
        root γ cb ∗ cyclic_runtime after None))%I.

  Definition cyclic_release_spec : iProp Σ :=
    (□ ∀ ref cb w, pending_callback γ κ δ (ref,cb) -∗ cyclic_runtime w None -∗
      run release (ref,cb) (λ _, ∃ after, ⌜release_roots model [(ref,cb)] w after⌝ ∗
        cyclic_runtime after None))%I.

  Definition handled_callback ref cb w after :=
    exists out mid, notify model cb ref w out mid /\
      match out with
      | Returned value => drop_result model value mid after
      | Raised e => unraisable model (Some cb) e mid after
      end.

  Lemma run_cyclic_callback w ref cb :
    cyclic_notify_spec -∗ cyclic_discard_spec -∗ cyclic_report_spec -∗
    pending_callback γ κ δ (ref,cb) -∗ cyclic_runtime w None -∗
    run (notification_binding invoke discard report) (ref,cb) (λ _,
      ∃ after, ⌜dead model w ref /\ handled_callback ref cb w after⌝ ∗
        pending_callback γ κ δ (ref,cb) ∗ cyclic_runtime after None)%I.
  Proof.
    iIntros "#Hcall #Hdiscard #Hreport Hjob Hw".
    iDestruct (job_is_dead with "Hw Hjob") as %Hdead.
    iDestruct "Hjob" as "(Horigin & Hclosed & Hr & Hcb)".
    iApply (run_wand invoke with "(Hcall [//] Hr Hcb Hw)"). iIntros (out) "H".
    iDestruct "H" as (mid Hinvoke) "(Hr & Hcb & Hout & Hw)".
    destruct out as [value|e].
    - iApply (run_wand with "(Hdiscard Hout Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. iFrame.
      iPureIntro. split; first done. by exists (Returned value), mid.
    - iApply (run_wand with "(Hreport Hcb Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hreport) "[Hcb Hw]". iExists after. iFrame.
      iPureIntro. split; first done. by exists (Raised e), mid.
  Qed.

  Fixpoint run_cyclic_jobs (jobs : list (Id * Id)) (Φ : unit -> iProp Σ) :=
    match jobs with
    | [] => Φ tt
    | job :: tail => run (notification_binding invoke discard report) job
        (λ _, run release job (λ _, run_cyclic_jobs tail Φ))
    end.

  Definition cyclic_jobs_binding : binding Σ (list (Id * Id)) unit.
  Proof.
    refine {| run := run_cyclic_jobs |}.
    intros jobs Φ Ψ. induction jobs as [|job tail IH]; iIntros "H Hk".
    - by iApply "Hk".
    - iApply (run_wand (notification_binding _ _ _) with "H"). iIntros (u) "H".
      iApply (run_wand release with "H"). iIntros (v) "H". iApply (IH with "H Hk").
  Defined.

  Lemma run_cyclic_batch w jobs :
    cyclic_notify_spec -∗ cyclic_discard_spec -∗ cyclic_report_spec -∗ cyclic_release_spec -∗
    callback_batch γ κ δ jobs -∗ cyclic_runtime w None -∗
    run cyclic_jobs_binding jobs (λ _, ∃ after,
      ⌜cyclic_delivery model jobs w after⌝ ∗ cyclic_runtime after None)%I.
  Proof.
    revert w. induction jobs as [|[ref cb] jobs IH]; intros w;
      iIntros "#Hcall #Hdiscard #Hreport #Hrelease Hjobs Hw".
    - iExists w. iFrame. iPureIntro. constructor.
    - iDestruct "Hjobs" as "[Hjob Hjobs]".
      iPoseProof (run_cyclic_callback with "Hcall Hdiscard Hreport Hjob Hw") as "H".
      iApply (run_wand (notification_binding _ _ _) with "H"). iIntros (u) "H".
      iDestruct "H" as (ready Hstep) "[Hjob Hw]".
      iApply (run_wand release with "(Hrelease Hjob Hw)"). iIntros (u') "H".
      iDestruct "H" as (next Hreleased) "Hw".
      iPoseProof (IH with "Hcall Hdiscard Hreport Hrelease Hjobs Hw") as "Hnext".
      iApply (run_wand cyclic_jobs_binding with "Hnext").
      iIntros (v) "H". iDestruct "H" as (after Htail) "Hw". iExists after. iFrame.
      destruct Hstep as [Hdead (out & mid & Hnotify & Hclean)].
      iPureIntro. eapply CyclicNext; eassumption.
  Qed.
End Delivery.
