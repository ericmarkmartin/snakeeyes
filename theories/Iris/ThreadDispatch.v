From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadStart.
From SnakeEyes.Iris Require Import Contract Threads ThreadRegistry ThreadStart.

(* A dispatch receipt is a persistent record of submission. Only the
   exclusive worker ticket can authorize execution or stopping. *)
Section Dispatch.
  Context {F A I : Type} `{Countable Native, Countable T, Countable D,
    !ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T), !ghost_mapG Σ (worker_id Native) (F * A)}.
  Variable domain : I -> D.
  Variable γ : schedule_names.
  Variable finished : worker_id Native -> iProp Σ.
  Variable execute : binding Σ (worker_id Native * F * A) unit.
  Implicit Types (κ : gname) (s : schedule Native T I D) (parent w : worker_id Native)
    (m : gmap (worker_id Native) (F * A)) (f : F) (a : A) (P : iProp Σ).

  Definition detached_ticket w := worker_ticket γ w (@WorkerDetached T).
  Definition dispatch_log κ m : iProp Σ := ghost_map_auth κ 1 m.
  Definition receipt κ w f a : iProp Σ := (w ↪[κ]□ (f,a))%I.
  Global Instance receipt_persistent κ w f a : Persistent (receipt κ w f a).
  Proof. apply _. Qed.

  Lemma new_dispatch_log : ⊢ |==> ∃ κ, dispatch_log κ ∅.
  Proof. exact (ghost_map_alloc_empty (K:=worker_id Native) (V:=F * A)). Qed.

  Lemma receipt_unique κ w f a f' a' :
    receipt κ w f a -∗ receipt κ w f' a' -∗ ⌜f = f' /\ a = a'⌝.
  Proof.
    iIntros "H H'". iDestruct (ghost_map_elem_agree with "H H'") as %[= -> ->]. done.
  Qed.

  Lemma submit κ m w f a P :
    m !! w = None ->
    dispatch_log κ m -∗ detached_ticket w -∗ callback detached_ticket finished execute f a P -∗
    P ==∗ dispatch_log κ (<[w := (f,a)]> m) ∗ receipt κ w f a ∗
      job detached_ticket finished execute w f a.
  Proof.
    iIntros (Hnew) "Hm Hw Hcb HP".
    iMod (ghost_map_insert_persist w (f,a) with "Hm") as "[Hm Hreceipt]"; first done.
    iModIntro. iFrame "Hm Hreceipt". iSplitL "Hw"; first done. iExists P. by iFrame.
  Qed.

  Lemma first_dispatch κ m s parent id f a P :
    active_worker (native_workers s) parent ->
    native_workers s !! id = None -> m !! Worker id 0 = None ->
    scheduler_store domain γ s -∗ dispatch_log κ m -∗
    callback detached_ticket finished execute f a P -∗ P ==∗
    scheduler_store domain γ (add_worker s id) ∗ dispatch_log κ (<[Worker id 0 := (f,a)]> m) ∗
      ⌜register_launch s parent (Some (Worker id 0)) (add_worker s id)⌝ ∗
      receipt κ (Worker id 0) f a ∗ job detached_ticket finished execute (Worker id 0) f a.
  Proof.
    iIntros (Hparent Hfresh Hnew) "Hs Hm Hcb HP".
    iMod (new_worker domain γ s id Hfresh with "Hs") as "[Hs Hw]".
    iMod (submit _ _ _ _ _ _ Hnew with "Hm Hw Hcb HP") as "(Hm & Hreceipt & Hjob)".
    iModIntro. iFrame. iPureIntro. split; first done.
    split; first by left. split; last done. by rewrite /next_worker /= Hfresh.
  Qed.

  Lemma next_dispatch κ m s parent w f a P :
    let next := Worker (native_id w) (S (generation w)) in
    active_worker (native_workers s) parent -> m !! next = None ->
    scheduler_store domain γ s -∗ dispatch_log κ m -∗ worker_ticket γ w (@WorkerExited T) -∗
    callback detached_ticket finished execute f a P -∗ P ==∗
    scheduler_store domain γ (add_worker s (native_id w)) ∗ dispatch_log κ (<[next := (f,a)]> m) ∗
      ⌜register_launch s parent (Some next) (add_worker s (native_id w))⌝ ∗
      receipt κ next f a ∗ job detached_ticket finished execute next f a.
  Proof.
    iIntros (next Hparent Hnew) "Hs Hm Hw Hcb HP".
    iDestruct (worker_lookup with "Hs Hw") as %Hexit.
    iMod (reuse_worker with "Hs Hw") as "(Hs & Hw & _)".
    iMod (submit _ _ _ _ _ _ Hnew with "Hm Hw Hcb HP") as "(Hm & Hreceipt & Hjob)".
    iModIntro. iFrame. iPureIntro. split; first done. split.
    - right. by exists (generation w).
    - split; last done. exact (proj1 (reused_worker _ _ Hexit)).
  Qed.

  Lemma unique_job w f a f' a' :
    job detached_ticket finished execute w f a -∗
    job detached_ticket finished execute w f' a' -∗ False.
  Proof.
    iIntros "[Ha _] [Hb _]". iDestruct (ghost_map_elem_ne with "Ha Hb") as %Hbad. done.
  Qed.

  (* This update requires a detached worker. A no-return function
     contract alone supplies no evidence that the scheduler ran it. *)
  Lemma retire_dispatched κ s w f a :
    scheduler_store domain γ s -∗ detached_ticket w -∗ receipt κ w f a ==∗
    scheduler_store domain γ (exit_worker s w) ∗ worker_ticket γ w (@WorkerExited T) ∗
      receipt κ w f a ∗ ⌜stop_step s w (exit_worker s w) /\ obsolete (native_workers (exit_worker s w)) w⌝.
  Proof.
    iIntros "Hs Hw Hreceipt". iDestruct (worker_lookup with "Hs Hw") as %Hd.
    iMod (stop_worker with "Hs Hw") as "(Hs & Hw & %Hgone)".
    iModIntro. iFrame. iPureIntro. done.
  Qed.
End Dispatch.
