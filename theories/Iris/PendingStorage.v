From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result PendingCalls.
From SnakeEyes.Iris Require Import Contract PendingCalls.

Definition pendingΣ (F A : Type) : gFunctors :=
  #[ghost_varΣ (list (F * A)); ghost_mapΣ nat (F * A); ghost_varΣ bool].

Record queue_names := QueueNames {
  queue_name : gname;
  log_name : gname;
  guard_name : gname
}.

Section Queue.
  Context {W F A Internal E : Type} `{!ghost_varG Σ (list (F * A)),
    !ghost_mapG Σ nat (F * A), !ghost_varG Σ bool}.
  Variable model : pending_model W F A Internal E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable completed : F -> A -> iProp Σ.
  Variable execute : binding Σ (F * A) (api_result unit E).
  Local Notation job := (pending_job model runtime completed execute).
  Local Notation callback := (pending_callback model runtime completed execute).
  Implicit Types (γ : queue_names) (q : list (F * A)) (f : F) (a : A) (P : iProp Σ) (busy : bool).

  Definition queue_store γ q : iProp Σ :=
    (⌜(length q <= public_capacity)%nat⌝ ∗ ghost_var (queue_name γ) 1 q ∗
      (∃ m : gmap nat (F * A), ghost_map_auth (log_name γ) 1 m) ∗
      [∗ list] call ∈ q, job call)%I.

  Definition submitted γ f a : iProp Σ := (∃ n : nat, n ↪[log_name γ]□ (f,a))%I.
  Global Instance submitted_persistent γ f a : Persistent (submitted γ f a).
  Proof. apply _. Qed.

  Definition guard_store γ busy : iProp Σ :=
    (ghost_var (guard_name γ) (1/2) busy ∗
     if busy then True else ghost_var (guard_name γ) (1/2) false)%I.
  Definition handling_ticket γ : iProp Σ := ghost_var (guard_name γ) (1/2) true.

  Lemma allocate_queue : ⊢ |==> ∃ γ, queue_store γ [] ∗ guard_store γ false.
  Proof.
    iMod (ghost_var_alloc ([] : list (F * A))) as (name) "Hq".
    iMod (ghost_map_alloc_empty (K:=nat) (V:=F * A)) as (log) "Hlog".
    iMod (ghost_var_alloc false) as (guard) "[Ha Hb]".
    iModIntro. iExists (QueueNames name log guard).
    rewrite /queue_store /guard_store /=. iFrame. iPureIntro. lia.
  Qed.

  Lemma enter_guard γ :
    guard_store γ false ==∗ guard_store γ true ∗ handling_ticket γ.
  Proof.
    iIntros "[Ha Hb]". iMod (ghost_var_update_halves true with "Ha Hb") as "[Ha Hb]".
    iModIntro. rewrite /guard_store /handling_ticket. by iFrame.
  Qed.

  Lemma currently_handling γ busy :
    guard_store γ busy -∗ handling_ticket γ -∗ ⌜busy = true⌝.
  Proof. iIntros "[Ha _] Hb". iApply (ghost_var_agree with "Ha Hb"). Qed.

  Lemma unique_handler γ busy :
    guard_store γ busy -∗ handling_ticket γ -∗ handling_ticket γ -∗ False.
  Proof.
    iIntros "[Ha _] Hb Hc". rewrite /handling_ticket. iCombine "Ha Hb" as "Hfull".
    iDestruct (ghost_var_valid_2 with "Hfull Hc") as %[Hle _].
    iPureIntro. by apply Qp.not_add_le_l in Hle.
  Qed.

  Lemma leave_guard γ :
    guard_store γ true -∗ handling_ticket γ ==∗ guard_store γ false.
  Proof.
    iIntros "[Ha _] Hb". iApply (ghost_var_update_halves false with "Ha Hb").
  Qed.

  (* Publication and rejection occur at the queue decision point.
     Producers need no handling ticket, including a running callback. *)
  Lemma enqueue γ q f a P :
    queue_store γ q -∗ callback f a P -∗ P ==∗
    ∃ ok after, ⌜offer public_capacity q (f,a) ok after⌝ ∗ queue_store γ after ∗
      if ok then submitted γ f a else callback f a P ∗ P.
  Proof.
    iIntros "Hq Hcb HP". rewrite /offer.
    destruct (Nat.ltb (length q) public_capacity) eqn:Hroom.
    - iDestruct "Hq" as "(%Hbound & Hq & Hlog & Hjobs)".
      iDestruct "Hlog" as (m) "Hlog".
      set n := fresh (dom m).
      have Hnew : m !! n = None by apply not_elem_of_dom, is_fresh.
      iMod (ghost_var_update (q ++ [(f,a)]) with "Hq") as "Hq".
      iMod (ghost_map_insert_persist n (f,a) Hnew with "Hlog") as "[Hlog Hissued]".
      iModIntro. iExists true, (q ++ [(f,a)]). iSplit; first done.
      iSplitR "Hissued"; last by iExists n.
      rewrite /queue_store big_sepL_app big_sepL_singleton. iFrame "Hq Hjobs". iSplit.
      { iPureIntro. apply Nat.ltb_lt in Hroom. rewrite length_app /=. lia. }
      iSplitL "Hlog"; first by iExists _. iExists P. by iFrame.
    - iModIntro. iExists false, q. iSplit; first done. by iFrame.
  Qed.

  Lemma pop γ q call :
    queue_store γ (call :: q) -∗ handling_ticket γ ==∗
    queue_store γ q ∗ handling_ticket γ ∗ job call.
  Proof.
    iIntros "(%Hbound & Hq & Hlog & Hcall & Hjobs) Ht".
    iMod (ghost_var_update q with "Hq") as "Hq". iModIntro.
    rewrite /queue_store. iFrame. iPureIntro. simpl in Hbound. lia.
  Qed.

  (* A callback can schedule a second job while the first is outside
     the mutex. The same handler remains responsible for the queue. *)
  Lemma requeue γ first f a P :
    queue_store γ [first] -∗ guard_store γ false -∗ callback f a P -∗ P ==∗
    queue_store γ [(f,a)] ∗ guard_store γ true ∗ handling_ticket γ ∗ job first ∗ submitted γ f a.
  Proof.
    iIntros "Hq Hguard Hcb HP".
    iMod (enter_guard with "Hguard") as "[Hguard Ht]".
    iMod (pop with "Hq Ht") as "(Hq & Ht & Hfirst)".
    iMod (enqueue with "Hq Hcb HP") as (ok after Hoffer) "[Hq Hnext]".
    destruct Hoffer as [-> ->]. iModIntro.
    iSplitL "Hq"; first done. iSplitL "Hguard"; first done.
    iSplitL "Ht"; first done. iSplitL "Hfirst"; done.
  Qed.
End Queue.
