From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ExceptionStack ThreadIdentity Threads ThreadSwitch.
From SnakeEyes.Iris Require Import Ownership Allocation Reference ExceptionStack ThreadIdentity Threads ThreadRegistry.

Section Execution.
  Context {I E : Type} `{Countable Native, Countable T, Countable D, Countable Id,
    !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack E),
    !ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T)}.
  Variable domain : I -> D.
  Variable graph : I -> object_names.
  Variable ex : I -> E -> Id.
  Local Notation machine := (schedule Native T I D).
  Implicit Types (γ : schedule_names) (s : machine) (w worker : worker_id Native)
    (t : T) (i : I) (h : object_heap Id) (η : gname) (frames : handler_stack E) (err : option E).

  Definition interpreter_heap i h : iProp Σ :=
    (∃ roots, object_store (graph i) h roots)%I.

  (* Only the roots and handler control are thread-local. A detached
     state keeps no snapshot of the shared interpreter heap. *)
  Definition local_exceptions i η frames err : iProp Σ :=
    (indicator_root (graph i) (ex i) err ∗ handler_control η frames ∗
       [∗ list] value ∈ handler_slots frames, indicator_root (graph i) (ex i) value)%I.

  Definition saved_thread γ w t i η frames err : iProp Σ :=
    (state_ticket γ t w i ∗ local_exceptions i η frames err)%I.

  Definition executing_thread γ w t i η h frames err : iProp Σ :=
    (running_ticket domain γ w t i ∗ thread_state (graph i) (ex i) η h frames err)%I.

  Lemma thread_components i η h frames err :
    thread_state (graph i) (ex i) η h frames err ⊣⊢
      interpreter_heap i h ∗ local_exceptions i η frames err.
  Proof.
    iSplit.
    - iIntros "(Hg & Hcontrol & Hframes)". iDestruct "Hg" as (roots) "[Hs Herr]".
      by iFrame.
    - iIntros "[Hheap (Herr & Hcontrol & Hframes)]". iDestruct "Hheap" as (roots) "Hs".
      by iFrame.
  Qed.

  Lemma initialize_saved γ w t i :
    state_ticket γ t w i ==∗ ∃ η, saved_thread γ w t i η (Handlers None []) None.
  Proof.
    iIntros "Ht". iMod (new_control (E:=E)) as (η) "Hctrl".
    iModIntro. iExists η. rewrite /saved_thread /local_exceptions /=. by iFrame.
  Qed.

  Lemma saved_pending_live γ w t i η h frames e :
    saved_thread γ w t i η frames (Some e) -∗ interpreter_heap i h -∗ ⌜live h (ex i e)⌝.
  Proof.
    iIntros "[_ Hlocal] Hheap". iApply (pending_root_live (graph i) (ex i) η h frames e).
    rewrite thread_components. by iFrame.
  Qed.

  Lemma saved_handler_live γ w t i η h frames err e :
    visible_handler frames = Some e ->
    saved_thread γ w t i η frames err -∗ interpreter_heap i h -∗ ⌜live h (ex i e)⌝.
  Proof.
    iIntros (Hvis) "[_ Hlocal] Hheap". iApply (visible_root_live (graph i) (ex i) η h frames err e Hvis).
    rewrite thread_components. by iFrame.
  Qed.

  Lemma start_execution γ s status w t i η h frames err :
    outside_finalization status ->
    scheduler_store domain γ s -∗ worker_ticket γ w (@WorkerDetached T) -∗
    saved_thread γ w t i η frames err -∗ domain_ticket γ (domain i) (None : option T) -∗
    interpreter_heap i h ==∗
    scheduler_store domain γ (attach_state domain s w t i) ∗
      executing_thread γ w t i η h frames err ∗
      ⌜acquire_thread domain status w t i s (attach_state domain s w t i)⌝.
  Proof.
    iIntros (Hstatus) "Hs Hw [Ht Hlocal] Hd Hheap".
    iMod (attach_worker _ _ _ _ _ _ _ Hstatus with "Hs Hw Ht Hd") as "(Hs & Hrun & %Hstep)".
    iModIntro. rewrite /executing_thread thread_components. by iFrame.
  Qed.

  Lemma save_execution γ s w t i η h frames err :
    scheduler_store domain γ s -∗ executing_thread γ w t i η h frames err ==∗
    scheduler_store domain γ (detach_state domain s w i) ∗ worker_ticket γ w (@WorkerDetached T) ∗
      saved_thread γ w t i η frames err ∗ domain_ticket γ (domain i) (None : option T) ∗
      interpreter_heap i h ∗ ⌜release_thread domain w t i s (detach_state domain s w i)⌝.
  Proof.
    rewrite /executing_thread thread_components. iIntros "Hs [Hrun [Hheap Hlocal]]".
    iMod (detach_worker with "Hs Hrun") as "(Hs & Hw & Ht & Hd & %Hstep)".
    by iFrame.
  Qed.

  Lemma allocate_while_attached γ w t i η h frames err x c k :
    h !! x = None -> is_class h c -> initial_edges h k ->
    let d := initial_record c k in
    executing_thread γ w t i η h frames err ==∗
    executing_thread γ w t i η (<[x := Some d]> h) frames err ∗ object_fact (graph i) x 1 d.
  Proof.
    iIntros (Hfresh Hclass Hedges d) "[Hrun Hthread]".
    rewrite /executing_thread !thread_components. iDestruct "Hthread" as "[Hheap Hlocal]".
    iDestruct "Hheap" as (roots) "Hs".
    iMod (allocate_initialized _ _ _ x c k Hfresh Hclass Hedges with "Hs") as "[Hs $]".
    by iFrame.
  Qed.

  Lemma transfer_saved (allowed : T -> worker_id Native -> worker_id Native -> I -> Prop)
      (permit : T -> worker_id Native -> worker_id Native -> I -> iProp Σ)
      γ s status t w worker i mode η frames err :
    outside_finalization status -> unattached s t -> mode ≠ WorkerExited ->
    (permit t w worker i -∗ ⌜allowed t w worker i⌝) -∗ permit t w worker i -∗
    scheduler_store domain γ s -∗ saved_thread γ w t i η frames err -∗
    worker_ticket γ worker (mode : worker_mode T) ==∗
    scheduler_store domain γ (bind_thread s t worker i) ∗ saved_thread γ worker t i η frames err ∗
    worker_ticket γ worker mode ∗
    ⌜rebind_thread allowed status t w worker i s (bind_thread s t worker i)⌝.
  Proof.
    iIntros (Hstatus Hfree Hactive) "Hallows Hpermit Hs [Ht Hlocal] Hw".
    iMod (move_registration domain allowed permit _ _ status _ _ _ _ _
      Hstatus Hfree Hactive with "Hallows Hpermit Hs Ht Hw") as "(Hs & Ht & Hw & %Hstep)".
    by iFrame.
  Qed.

  Context `{!ghost_varG Σ execution_stage}.
  Variable process : gname.
  Variable interpreter : I -> gname.

  (* The worker stays detached while another party owns the domain and
     shared heap. The guard stays with the caller even while it waits.
     The saved error and handler stack survive an arbitrary heap change. *)
  Lemma restore_after_interference γ s status w t i η h frames err q
      (gap : machine -> machine -> Prop) (Q : machine -> object_heap Id -> iProp Σ) :
    let released := detach_state domain s w i in
    status_control process (interpreter i) status -∗ running_guard process (interpreter i) q -∗
    scheduler_store domain γ s -∗ executing_thread γ w t i η h frames err -∗
    (status_control process (interpreter i) status -∗ scheduler_store domain γ released -∗
       domain_ticket γ (domain i) (None : option T) -∗ interpreter_heap i h ==∗
       ∃ ready status' h', status_control process (interpreter i) status' ∗
         scheduler_store domain γ ready ∗ domain_ticket γ (domain i) (None : option T) ∗
         interpreter_heap i h' ∗ ⌜gap released ready⌝ ∗ Q ready h') ==∗
    ∃ ready status' h', let after := attach_state domain ready w t i in
      status_control process (interpreter i) status' ∗ running_guard process (interpreter i) q ∗
      scheduler_store domain γ after ∗ executing_thread γ w t i η h' frames err ∗
      ⌜swap_thread domain gap status' w (Some (t,i)) (Some (t,i)) s after⌝ ∗ Q ready h'.
  Proof.
    iIntros (released) "Hstatus Hguard Hs Hrun Hnext".
    iMod (save_execution with "Hs Hrun") as "(Hs & Hw & Hsaved & Hd & Hheap & %Hrelease)".
    iMod ("Hnext" with "Hstatus Hs Hd Hheap") as (ready status' h')
      "(Hstatus & Hs & Hd & Hheap & %Hgap & HQ)".
    iDestruct (guarded_status with "Hstatus Hguard") as %Hready.
    iMod (start_execution _ _ _ _ _ _ _ _ _ _ Hready with "Hs Hw Hsaved Hd Hheap")
      as "(Hs & Hrun & %Hacquire)".
    iModIntro. iExists ready, status', h'. iFrame. iPureIntro.
    by exists released, ready.
  Qed.
End Execution.
