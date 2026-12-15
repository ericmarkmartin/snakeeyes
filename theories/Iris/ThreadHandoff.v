From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ExceptionStack ThreadIdentity Threads ThreadSwitch.
From SnakeEyes.Iris Require Import Ownership Allocation Reference ExceptionStack
  ThreadIdentity Threads ThreadRegistry ThreadExecution.

(* Two native workers, one interpreter and one lock. Thread 10 suspends
   with exception 7 both pending and handled. Thread 20 allocates 8 in
   the same interpreter. Thread 10 resumes with both exception roots
   intact and the new object present. *)
Section Handoff.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !ghost_mapG Σ nat (worker_slot nat), !ghost_mapG Σ nat (option (thread_home nat unit)),
    !ghost_mapG Σ unit (option nat), !ghost_varG Σ execution_stage}.
  Local Notation lock := (id : unit -> unit).
  Local Notation ex := (λ _ : unit, (id : nat -> nat)).
  Local Notation status := (RunStatus Serving Serving).
  Local Notation first := (Worker 1 0).
  Local Notation second := (Worker 2 0).
  Local Notation empty := (Handlers None [] : handler_stack nat).
  Local Notation active := (push_frame (Some 7) empty).

  Example exchange_interpreter :
    ⊢ |==> ∃ κ s γ η η' h,
      scheduler_store lock κ s ∗
      executing_thread lock (λ _, γ) ex κ first 10 tt η h active (Some 7) ∗
      frame_ticket η empty ∗ worker_ticket κ second (@WorkerDetached nat) ∗
      saved_thread (λ _, γ) ex κ second 20 tt η' empty None ∗
      object_fact γ 8 1 (initial_record 0 Ordinary) ∗
      ⌜live h 7 ∧ live h 8 ∧ current_thread s first = Some (Some 10) ∧
        current_thread s second = Some None⌝.
  Proof.
    iMod new_status as (process interp) "[Hstatus Hguard]".
    iMod (new_schedule (Native:=nat) (T:=nat) lock) as (κ) "Hs".
    iMod (new_domain _ _ _ tt with "Hs") as "[Hs Hd]"; first done.
    iMod (new_worker _ _ _ 1 with "Hs") as "[Hs Hfirst]"; first done.
    iMod (new_worker _ _ _ 2 with "Hs") as "[Hs Hsecond]"; first done.
    iMod (register_state _ _ _ status 10 _ tt _ with "Hs Hfirst") as "(Hs & Hfirst & Ha & _)";
      [done|done|discriminate|].
    iMod (register_state _ _ _ status 20 _ tt _ with "Hs Hsecond") as "(Hs & Hsecond & Hb & _)";
      [done|done|discriminate|].
    iMod (new_interpreter_class 0) as (γ) "[Hobjects Hclass]".
    iDestruct (initial_class_fact with "Hobjects Hclass") as %Hclass.
    iMod (allocate_initialized _ _ _ 7 0 Ordinary with "Hobjects") as "[Hobjects Herror]";
      [done|done|done|].
    iDestruct (initial_class_fact with "Hobjects Hclass") as %Hmeta.
    iDestruct (object_lookup with "Hobjects Herror") as %Herror.
    iMod (root_acquire _ _ _ 7 with "Hobjects") as "[Hobjects Hpending]"; first by eexists.
    iMod (root_duplicate with "Hobjects Hpending") as "(Hobjects & Hpending & Hhandled)".
    iMod (initialize_saved (λ _, γ) ex with "Ha") as (η) "Ha".
    iMod (initialize_saved (λ _, γ) ex with "Hb") as (η') "Hb".
    iMod (start_execution lock (λ _, γ) ex _ _ status _ _ _ _ _ _ _
      with "Hs Hfirst Ha Hd [Hobjects]") as "(Hs & [Hrun Hthread] & _)";
      [done|by iExists _; iFrame|].
    iMod (push_handler _ _ _ _ _ _ (Some 7) with "Hthread Hhandled") as "[Hthread Hframe]".
    iDestruct (swap_pending _ _ _ _ _ _ (Some 7) with "Hthread Hpending") as "[Hthread _]".
    iMod (restore_after_interference lock (λ _, γ) ex process (λ _, interp)
      _ _ _ _ _ _ _ _ _ _ _ eq
      (λ _ h', worker_ticket κ second (@WorkerDetached nat) ∗
        saved_thread (λ _, γ) ex κ second 20 tt η' empty None ∗
        object_fact γ 8 1 (initial_record 0 Ordinary) ∗ ⌜live h' 8⌝)%I
      with "Hstatus Hguard Hs [Hrun Hthread] [Hsecond Hb]") as (ready phase h')
        "(Hstatus & Hguard & Hs & [Hrun Hthread] & _ & Hsecond & Hb & Hnew & %Hlive)".
    { by iFrame. }
    { iIntros "Hstatus Hs Hd Hheap".
      iMod (start_execution lock (λ _, γ) ex _ _ status _ _ _ _ _ _ _
        with "Hs Hsecond Hb Hd Hheap") as "(Hs & Hother & %Hacquire)"; first done.
      iMod (allocate_while_attached _ _ _ _ _ _ _ _ _ _ _ 8 0 Ordinary with "Hother")
        as "[Hother Hnew]"; [done|done|done|].
      iMod (save_execution with "Hs Hother") as "(Hs & Hsecond & Hb & Hd & Hheap & _)".
      iModIntro. iExists _, status, _. iFrame. iPureIntro. split.
      - symmetry. eapply release_immediately. exact (proj1 Hacquire).
      - exists (initial_record 0 Ordinary). by rewrite /object_at lookup_insert_eq. }
    iDestruct (pending_root_live with "Hthread") as %Hpending.
    iDestruct (visible_root_live _ _ _ _ active _ 7 eq_refl with "Hthread") as %Hhandled.
    iDestruct (running_queries with "Hs Hrun") as %[Hcurrent _].
    iDestruct (detached_query with "Hs Hsecond") as %Hdetached.
    iModIntro. iExists κ, _, γ, η, η', h'. by iFrame.
  Qed.
End Handoff.

Section Isolation.
  Context {I E : Type} `{Countable Native, Countable T, Countable D, Countable Id,
    !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack E),
    !ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T)}.
  Variable domain : I -> D.
  Variable graph : I -> object_names.
  Variable ex : I -> E -> Id.

  Lemma concurrent_interpreters κ w t i η h frames err w' t' j η' h' frames' err' :
    executing_thread domain graph ex κ w t i η h frames err -∗
    executing_thread domain graph ex κ w' t' j η' h' frames' err' -∗
    ⌜domain i ≠ domain j ∧ heap_name (graph i) ≠ heap_name (graph j)⌝.
  Proof.
    iIntros "[Ha [Hga _]] [Hb [Hgb _]]".
    iDestruct (running_separation with "Ha Hb") as %(_ & _ & Hdomains).
    iDestruct "Hga" as (roots) "[(_ & _ & Hma & _) _]".
    iDestruct "Hgb" as (roots') "[(_ & _ & Hmb & _) _]".
    destruct (decide (heap_name (graph i) = heap_name (graph j))) as [Heq|Hne]; last done.
    rewrite Heq. iDestruct (ghost_map_auth_valid_2 with "Hma Hmb") as %[Hbad _].
    iPureIntro. exfalso. by apply Qp.not_add_le_l in Hbad.
  Qed.
End Isolation.

(* Both heaps can use logical object number 0 independently. *)
Section Parallel.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !ghost_mapG Σ nat (worker_slot nat), !ghost_mapG Σ nat (option (thread_home nat bool)),
    !ghost_mapG Σ bool (option nat)}.
  Local Notation lock := (id : bool -> bool).
  Local Notation ex := (λ _ : bool, (id : nat -> nat)).
  Local Notation status := (RunStatus Serving Serving).
  Local Notation first := (Worker 1 0).
  Local Notation second := (Worker 2 0).
  Local Notation empty := (Handlers None [] : handler_stack nat).
  Local Notation heap := (<[0 := Some (initial_record 0 (ClassBases []))]> ∅ : object_heap nat).

  Example independent_interpreters :
    ⊢ |==> ∃ κ s graph η η',
      scheduler_store lock κ s ∗
      executing_thread lock graph ex κ first 10 false η heap empty None ∗
      executing_thread lock graph ex κ second 20 true η' heap empty None ∗
      ⌜heap_name (graph false) ≠ heap_name (graph true) ∧
        current_thread s first = Some (Some 10) ∧ current_thread s second = Some (Some 20)⌝.
  Proof.
    iMod (new_schedule (Native:=nat) (T:=nat) lock) as (κ) "Hs".
    iMod (new_domain _ _ _ false with "Hs") as "[Hs Hd]"; first done.
    iMod (new_domain _ _ _ true with "Hs") as "[Hs Hd']"; first done.
    iMod (new_worker _ _ _ 1 with "Hs") as "[Hs Hfirst]"; first done.
    iMod (new_worker _ _ _ 2 with "Hs") as "[Hs Hsecond]"; first done.
    iMod (register_state _ _ _ status 10 _ false _ with "Hs Hfirst") as "(Hs & Hfirst & Ha & _)";
      [done|done|discriminate|].
    iMod (register_state _ _ _ status 20 _ true _ with "Hs Hsecond") as "(Hs & Hsecond & Hb & _)";
      [done|done|discriminate|].
    iMod (new_interpreter_class 0) as (a) "[Hobjects _]".
    iMod (new_interpreter_class 0) as (b) "[Hobjects' _]".
    set (graph := λ i : bool, if i then b else a).
    iMod (initialize_saved graph ex with "Ha") as (η) "Ha".
    iMod (initialize_saved graph ex with "Hb") as (η') "Hb".
    iMod (start_execution lock graph ex _ _ status _ _ _ _ heap _ _
      with "Hs Hfirst Ha Hd [Hobjects]") as "(Hs & Ha & _)"; [done|by iExists _; iFrame|].
    iMod (start_execution lock graph ex _ _ status _ _ _ _ heap _ _
      with "Hs Hsecond Hb Hd' [Hobjects']") as "(Hs & Hb & _)"; [done|by iExists _; iFrame|].
    iDestruct (concurrent_interpreters with "Ha Hb") as %[_ Hdistinct].
    iDestruct "Ha" as "[Hrun Ha]". iDestruct "Hb" as "[Hrun' Hb]".
    iDestruct (running_queries with "Hs Hrun") as %[Hcurrent _].
    iDestruct (running_queries with "Hs Hrun'") as %[Hcurrent' _].
    iModIntro. iExists κ, _, graph, η, η'. by iFrame.
  Qed.
End Parallel.
