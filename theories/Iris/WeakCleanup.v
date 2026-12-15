From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Exception Weakrefs WeakStorage.
From SnakeEyes.Iris Require Import Ownership Contract Reference WeakStorage.

Section Delivery.
  Context {Σ : gFunctors} {Id E : Type}.
  Variable invoke : binding Σ (Id * Id) (api_result Id E).
  Variable discard : binding Σ Id unit.
  Variable report : binding Σ (option Id) unit.

  Definition notification_binding : binding Σ (Id * Id) unit.
  Proof.
    refine {| run := λ job Φ, run invoke (job.2, job.1) (λ out,
      match out with
      | Returned value => run discard value Φ
      | Raised _ => run report (Some job.2) Φ
      end) |}.
    iIntros (job Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (out) "H". destruct out; iApply (run_wand with "H Hk").
  Defined.

  Fixpoint run_notifications (jobs : list (Id * Id)) (Φ : unit -> iProp Σ) :=
    match jobs with
    | [] => Φ tt
    | job :: rest => run notification_binding job (λ _, run_notifications rest Φ)
    end.

  Definition notifications_binding : binding Σ (list (Id * Id)) unit.
  Proof.
    refine {| run := run_notifications |}.
    intros jobs Φ Ψ. induction jobs as [|job rest IH]; iIntros "H Hk".
    - by iApply "Hk".
    - iApply (run_wand notification_binding with "H"). iIntros (u) "H".
      iApply (IH with "H Hk").
  Defined.

  Local Notation batch := (api_result (list (Id * Id)) E).
  Variable detach_entry : binding Σ Id batch.
  Variable release : binding Σ (list (Id * Id)) unit.

  Definition drain_binding : binding Σ Id unit.
  Proof.
    refine {| run := λ obj Φ, run detach_entry obj (λ out,
      match out with
      | Raised _ => run report None Φ
      | Returned jobs => run notifications_binding jobs (λ _, run release jobs Φ)
      end) |}.
    iIntros (obj Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (out) "H". destruct out as [jobs|e]; last by iApply (run_wand with "H Hk").
    iApply (run_wand with "H"). iIntros (u) "H". iApply (run_wand with "H Hk").
  Defined.

  Context {Saved : Type}.
  Variable take : binding Σ unit Saved.
  Variable restore : binding Σ Saved unit.

  (* These are actual save and restore operations supplied by the
     binding. The incoming indicator stays out of the callback state. *)
  Definition clear_binding : binding Σ Id unit.
  Proof.
    refine {| run := λ obj Φ, run take tt (λ saved,
      run drain_binding obj (λ _, run restore saved Φ)) |}.
    iIntros (obj Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (saved) "H". iApply (run_wand with "H"). iIntros (u) "H".
    iApply (run_wand with "H Hk").
  Defined.
End Delivery.

Section Cleanup.
  Context {E : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id)}.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ex : E -> Id.
  Variable rest : weak_world Id -> option E -> iProp Σ.
  Variable model : cleanup_model (weak_world Id) Id E.
  Hypothesis Hview : forall w ref, weak_view (weak model) w ref = inspect_weak w ref.

  Definition weak_runtime w err : iProp Σ :=
    (∃ roots, weak_store γ κ w roots ∗ indicator_root γ ex err ∗ rest w err)%I.

  Lemma retired_detached w err obj :
    weak_runtime w err -∗ retired γ obj -∗ ⌜detached (weak model) obj w⌝.
  Proof.
    iIntros "Hw Hdead". iDestruct "Hw" as (roots) "[[Hs _] _]".
    iDestruct (retired_absent with "Hs Hdead") as %[_ Hgone].
    iPureIntro. intros ref info Href Htarget. rewrite Hview in Href.
    apply Hgone. eapply inspected_live; eassumption.
  Qed.

  Lemma job_observes_death w err obj job :
    weak_runtime w err -∗ retired γ obj -∗ job_roots γ κ obj job -∗
    ⌜dead model w job.1⌝.
  Proof.
    iIntros "Hw Hdead (Horigin & Hr & _)".
    iDestruct "Hw" as (roots) "[[Hs Hm] _]". iDestruct "Horigin" as (k) "Horigin".
    iDestruct (ghost_map_lookup with "Hm Horigin") as %Hlink.
    iDestruct (retired_absent with "Hs Hdead") as %[Hgone _].
    iDestruct (root_live with "Hs Hr") as %[d Href].
    iPureIntro. unfold dead. rewrite Hview (inspect_known _ _ _ _ _ Hlink Href)
      /weak_target Hgone. by eexists.
  Qed.

  Local Notation jobs := (list (Id * Id)).
  Local Notation result := (api_result Id E).

  Definition callback_refs (out : result) : iProp Σ :=
    match out with Returned value => root γ value | Raised _ => emp%I end.

  Variable invoke : binding Σ (Id * Id) result.
  Variable discard : binding Σ Id unit.
  Variable report : binding Σ (option Id) unit.
  Variable detach_entry : binding Σ Id (api_result jobs E).
  Variable release : binding Σ jobs unit.

  Definition notify_spec : iProp Σ :=
    (□ ∀ cb ref w, root γ cb -∗ root γ ref -∗ weak_runtime w None -∗
       run invoke (cb, ref) (λ out, ∃ after,
        ⌜notify model cb ref w out after⌝ ∗ root γ cb ∗ root γ ref ∗
        callback_refs out ∗ weak_runtime after (pending_error out)))%I.

  Definition discard_spec : iProp Σ :=
    (□ ∀ value w, root γ value -∗ weak_runtime w None -∗
       run discard value (λ _, ∃ after, ⌜drop_result model value w after⌝ ∗
        weak_runtime after None))%I.

  Definition report_spec : iProp Σ :=
    (□ ∀ cb e w, indicator_root γ id cb -∗ weak_runtime w (Some e) -∗
       run report cb (λ _, ∃ after, ⌜unraisable model cb e w after⌝ ∗
        indicator_root γ id cb ∗ weak_runtime after None))%I.

  Definition processed ref cb w after :=
    exists out mid, notify model cb ref w out mid /\
      match out with
      | Returned value => drop_result model value mid after
      | Raised e => unraisable model (Some cb) e mid after
      end.

  Lemma deliver_one obj ref cb w :
    notify_spec -∗ discard_spec -∗ report_spec -∗
    job_roots γ κ obj (ref, cb) -∗ weak_runtime w None -∗
    run (notification_binding invoke discard report) (ref, cb) (λ _,
       ∃ after, ⌜processed ref cb w after⌝ ∗ job_roots γ κ obj (ref, cb) ∗
         weak_runtime after None)%I.
  Proof.
    iIntros "#Hcall #Hdiscard #Hreport (Horigin & Hr & Hcb) Hw".
    iApply (run_wand invoke with "(Hcall Hcb Hr Hw)"). iIntros (out) "H".
    iDestruct "H" as (mid Hcall) "(Hcb & Hr & Hout & Hw)".
    destruct out as [value|e].
    - iApply (run_wand discard with "(Hdiscard Hout Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. iFrame.
      iPureIntro. by exists (Returned value), mid.
    - iPoseProof ("Hreport" $! (Some cb) e mid with "Hcb Hw") as "H".
      iApply (run_wand report with "H"). iIntros (u) "H".
      iDestruct "H" as (after Hreported) "[Hcb Hw]". iExists after. iFrame.
      iPureIntro. by exists (Raised e), mid.
  Qed.

  Lemma deliver_all obj pending w :
    notify_spec -∗ discard_spec -∗ report_spec -∗
    retired γ obj -∗ pending_jobs γ κ obj pending -∗ weak_runtime w None -∗
    run (notifications_binding invoke discard report) pending (λ _,
      ∃ after, ⌜notify_all model obj pending w after⌝ ∗
        pending_jobs γ κ obj pending ∗ weak_runtime after None)%I.
  Proof.
    revert w. induction pending as [|[ref cb] tail IH]; intros w;
      iIntros "#Hcall #Hdiscard #Hreport #Hdead Hjobs Hw".
    - iExists w. iFrame. iPureIntro. constructor.
    - iDestruct "Hjobs" as "[Hjob Htail]".
      iDestruct (retired_detached with "Hw Hdead") as %Hdetached.
      iDestruct (job_observes_death with "Hw Hdead Hjob") as %Href.
      iPoseProof (deliver_one with "Hcall Hdiscard Hreport Hjob Hw") as "Hstep".
      iApply (run_wand (notification_binding _ _ _) with "Hstep").
      iIntros (u) "H". iDestruct "H" as (mid Hdone) "[Hjob Hw]".
      iPoseProof (IH mid with "Hcall Hdiscard Hreport Hdead Htail Hw") as "Hstep".
      iApply (run_wand (notifications_binding _ _ _) with "Hstep").
      iIntros (v) "H". iDestruct "H" as (after Hrest) "[Htail Hw]".
      iExists after. rewrite /pending_jobs big_sepL_cons. iFrame. iPureIntro.
      destruct Hdone as (out & ready & Hnotify & Hpost). eapply Next; eassumption.
  Qed.
  Variable deallocating : Id -> iProp Σ.

  Definition batch_roots obj (out : api_result jobs E) : iProp Σ :=
    match out with
    | Returned pending => pending_jobs γ κ obj pending
    | Raised _ => emp%I
    end.

  (* This profile commits retirement at detach. A deallocator must
     justify that commitment and supply the scheduled roots. *)
  Definition detach_spec : iProp Σ :=
    (□ ∀ obj w, deallocating obj -∗ weak_runtime w None -∗
      run detach_entry obj (λ out, ∃ mid, ⌜detach model obj w out mid⌝ ∗ retired γ obj ∗
        batch_roots obj out ∗ weak_runtime mid (pending_error out)))%I.

  Definition release_jobs_spec : iProp Σ :=
    (□ ∀ obj pending w, pending_jobs γ κ obj pending -∗ weak_runtime w None -∗
      run release pending (λ _, ∃ after, ⌜release_roots model pending w after⌝ ∗
        weak_runtime after None))%I.

  Lemma drain_notifications obj w :
    detach_spec -∗ notify_spec -∗ discard_spec -∗ report_spec -∗ release_jobs_spec -∗
    deallocating obj -∗ weak_runtime w None -∗
    run (drain_binding invoke discard report detach_entry release) obj (λ _,
      ∃ after, ⌜clear_weakrefs model obj w after⌝ ∗ retired γ obj ∗ weak_runtime after None)%I.
  Proof.
    iIntros "#Hdetach #Hcall #Hdiscard #Hreport #Hrelease Hdealloc Hw".
    iApply (run_wand detach_entry with "(Hdetach Hdealloc Hw)"). iIntros (out) "H".
    iDestruct "H" as (mid Hdetach) "(#Hdead & Hpending & Hw)".
    iDestruct (retired_detached with "Hw Hdead") as %Hmid.
    destruct out as [pending|e].
    - iPoseProof (deliver_all obj pending mid with
        "Hcall Hdiscard Hreport Hdead Hpending Hw") as "Hjobs".
      iApply (run_wand (notifications_binding invoke discard report) with "Hjobs").
      iIntros (u) "H". iDestruct "H" as (done Hnotified) "[Hpending Hw]".
      iApply (run_wand release with "(Hrelease Hpending Hw)"). iIntros (v) "H".
      iDestruct "H" as (after Hreleased) "Hw".
      iDestruct (retired_detached with "Hw Hdead") as %Hafter.
      iExists after. iFrame "Hdead Hw". iPureIntro. split; last assumption.
      exists (Returned pending), mid. split; first assumption. split; first assumption.
      by exists done.
    - iPoseProof ("Hreport" $! None e mid with "[] Hw") as "Hreporting"; first done.
      iApply (run_wand report with "Hreporting"). iIntros (u) "H".
      iDestruct "H" as (after Hreported) "[_ Hw]".
      iDestruct (retired_detached with "Hw Hdead") as %Hafter.
      iExists after. iFrame "Hdead Hw". iPureIntro. split; last done.
      by exists (Raised e), mid.
  Qed.

  Context {Saved : Type}.
  Variable saved_handle : option E -> Saved -> iProp Σ.
  Variable displaced : option E -> E -> weak_world Id -> weak_world Id -> Prop.
  Variable take : binding Σ unit Saved.
  Variable restore : binding Σ Saved unit.

  Definition saved_error err saved : iProp Σ :=
    (indicator_root γ ex err ∗ saved_handle err saved)%I.

  Definition clear_spec (entry : binding Σ Id unit) : iProp Σ :=
    (□ ∀ obj w err, deallocating obj -∗ weak_runtime w err -∗ run entry obj (λ _,
      ∃ after, ⌜clear_weakrefs model obj w after⌝ ∗ retired γ obj ∗ weak_runtime after err))%I.

  Theorem implement_weak_cleanup :
    take_spec weak_runtime saved_error take -∗
    replace_spec weak_runtime saved_error displaced restore -∗
    detach_spec -∗ notify_spec -∗ discard_spec -∗ report_spec -∗ release_jobs_spec -∗
    clear_spec (clear_binding invoke discard report detach_entry release take restore).
  Proof.
    iIntros "#Htake #Hrestore #Hdetach #Hcall #Hdiscard #Hreport #Hrelease !>"
      (obj w err) "Hdealloc Hw".
    iApply (run_wand take with "(Htake Hw)"). iIntros (saved) "[Hsaved Hw]".
    iPoseProof (drain_notifications obj w with
      "Hdetach Hcall Hdiscard Hreport Hrelease Hdealloc Hw") as "Hjobs".
    iApply (run_wand (drain_binding invoke discard report detach_entry release) with "Hjobs").
    iIntros (u) "H". iDestruct "H" as (after Hcleared) "[Hdead Hw]".
    iApply (run_wand restore with "(Hrestore Hsaved Hw)"). iIntros (v) "H".
    iDestruct "H" as (final Hrestore) "Hw". simpl in Hrestore. subst final.
    iExists after. by iFrame.
  Qed.
End Cleanup.
