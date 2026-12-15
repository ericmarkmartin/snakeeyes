From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadSwitch ExceptionStack GILState.
From SnakeEyes.Iris Require Import Contract GILScopes GILState.
From SnakeEyes.CAPI Require Import Binding.

(* The target's PyGILState_STATE is an unsigned enum. Its representation
   alone confers no authority to release a scope. *)
Definition gil_token (v : val) (old : prior_lock) :=
  val_to_Z v u32 = Some (match old with AlreadyHeld => 0 | NotHeld => 1 end)%Z.

Section API.
  Context {W I : Type} `{Countable Native, Countable T, Countable D,
    !refinedcG Σ, !ghost_mapG Σ nat (handler_stack (worker_id Native * gil_mode T))}.
  Variable model : gil_model W Native T I D.
  Variable worker : worker_id Native.
  Variable κ : gname.
  Variable runtime : auto_context T -> W -> iProp Σ.
  Variable address : W -> T -> loc.

  Definition ensure_api (f : loc) : iProp Σ :=
    ensure_spec model worker κ runtime gil_token
      (projected_binding (λ _ : unit, Call (Val f) []) id).

  Definition release_api (f : loc) : iProp Σ :=
    release_spec model worker κ runtime gil_token
      (projected_binding (λ v : val, Call (Val f) [Val v]) (λ _, tt)).

  Definition this_state_api (f : loc) : iProp Σ :=
    this_state_spec model worker κ runtime (λ w t v, pointer_value v (address w <$> t))
      (projected_binding (λ _ : unit, Call (Val f) []) id).

  (* This query may return a non-null pointer even while detached. *)
  Lemma query_saved f ctx w t :
    auto_valid model worker ctx w -> association ctx = SavedAssociation t ->
    this_state_api f -∗ auto_state worker κ runtime ctx w -∗
    WP Call (Val f) [] {{ v, ⌜val_to_loc v = Some (address w t) /\ (address w t).2 <> 0 /\
      current_thread (gil_schedule model w) worker = Some None⌝ ∗ auto_state worker κ runtime ctx w }}.
  Proof.
    iIntros (Hv Hsaved) "#Hget Hs".
    destruct (saved_still_associated _ _ _ _ _ Hv Hsaved) as (Hassoc & Hdetached & _).
    iApply (wp_wand with "(Hget [//] Hs)"). iIntros (v) "[%Hp Hs]".
    iFrame. iPureIntro. rewrite Hassoc in Hp. by destruct Hp.
  Qed.

  Lemma balanced_fresh ctx w value :
    association ctx = NoAssociation ->
    balanced_post model worker κ runtime gil_token ctx w (lock_on_entry ctx) value -∗
    ⌜val_to_Z value u32 = Some 1%Z⌝ ∗
    ∃ t after, ⌜balanced_scope model worker ctx w after /\
      thread_homes (gil_schedule model w) !! t = None /\
      thread_homes (gil_schedule model after) !! t = Some None /\
      current_thread (gil_schedule model after) worker = Some None⌝ ∗
      auto_state worker κ runtime ctx after.
  Proof.
    iIntros (Hnone) "[%Hv H]". iDestruct "H" as (after Hscope) "Hs".
    iSplit; first by rewrite /lock_on_entry Hnone in Hv.
    destruct Hscope as (t & during & Henter & Hexit).
    iExists t, after. iFrame. iPureIntro. split; first by exists t, during.
    split; last by eapply automatic_retired.
    destruct Henter as (_ & Hentry & _). rewrite /automatic_entry Hnone in Hentry.
    by destruct Hentry as (created & Hfresh & _).
  Qed.
End API.
