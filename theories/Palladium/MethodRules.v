From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Length.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources ActionUpdate
  SlotProgram MethodEffect.

Section Update.
  Context {W Slot F : Type} `{Countable Id, !objectsG Σ Id}.
  Variable m : runtime_model W Id Slot F.
  Variable fault : Id.
  Variable implementations : Slot -> option (F * Z).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation machine := (effectful_methods m fault implementations).
  Local Notation state := (graph_runtime heap γ id extra).
  Local Notation result := (method_result (maximum m) fault).
  Local Notation return_type := (api_result (length_value (maximum m)) Id).
  Local Notation update := (graph_update γ heap extra).

  (* Changing the pending root is necessary only when the callback
     returned normally and conversion of the scalar failed. *)
  Variable signal : ∀ w, state w None ==∗ state w (Some fault).

  Lemma convert_pending w answer r :
    state w (pending_error r) ==∗ state w (pending_error (result answer r)).
  Proof.
    destruct r as [[]|e]; last by iIntros "$".
    rewrite /method_result /raw_method_result /convert_scalar.
    destruct (Z.ltb answer 0); first by apply signal.
    rewrite /Sequences.checked_length. destruct (decide _); [by iIntros "$"|apply signal].
  Qed.

  Variable Γ : environment Σ W Id.
  Variable x : Id.
  Variable K : W -> return_type -> iProp Σ.
  Variable k : Slot.
  Variable f : F.
  Variable answer : Z.

  Hypothesis selected : ∀ w, state w None -∗ evidence Γ w -∗ ⌜lookup_length m w x = Some k⌝.
  Hypothesis definition_at : implementations k = Some (f,answer).

  Lemma method_update :
    update (invoke_callback m f) Γ x (λ w r, K w (result answer r)) ->
    update (size_action machine) Γ x K.
  Proof.
    iIntros (Hcall w) "Hx Hw Henv".
    iDestruct (selected w with "Hw Henv") as %Hslot.
    iDestruct (Hcall w with "Hx Hw Henv") as "[%Hprogress Hstep]".
    iSplit.
    { iPureIntro. destruct Hprogress as (r & after & Hact).
      exists (result answer r), after. apply (method_dispatch _ _ _ _ _ _ _ _ _ _ Hslot definition_at).
      by exists r. }
    iIntros (out after Hact).
    apply (method_dispatch _ _ _ _ _ _ _ _ _ _ Hslot definition_at) in Hact as (r & Hact & ->).
    iMod ("Hstep" $! r after with "[]") as "(Hx & Hw & HK)"; first done.
    iFrame "Hx HK". iApply convert_pending. done.
  Qed.

  Context `{!ghost_varG Σ (machine_state W Id)}.
  Local Notation op δ := (operation_typed γ δ heap extra).

  Theorem fallback_operation δ :
    (∀ w, state w None -∗ evidence Γ w -∗
      ⌜∀ key, lookup_length m w x = Some key -> implementations key = None⌝) ->
    (∀ token, op token (size_action m) Γ x K) ->
    op δ (size_action machine) Γ x K.
  Proof.
    intros Hguard Hordinary. apply typed_by_update.
    have Hupdate := proj1 (operation_update γ heap extra _ _ _ _) Hordinary.
    iIntros (w) "Hx Hw Henv".
    iDestruct (Hguard w with "Hw Henv") as %Hguarded.
    iDestruct (Hupdate w with "Hx Hw Henv") as "[%Hready Hstep]".
    iSplit.
    { iPureIntro. destruct Hready as (r & after & Hact).
      exists r, after. by apply fallback_dispatch. }
    iIntros (out after Hact). iApply ("Hstep" with "[]").
    iPureIntro. by apply (fallback_dispatch m fault implementations _ _ _ _ Hguarded).
  Qed.

  (* The callback proof describes its post-state, including all
     aliases, on both returns and exceptions. *)
  Theorem method_operation δ :
    (∀ token, op token (invoke_callback m f) Γ x (λ w r, K w (result answer r))) ->
    op δ (size_action machine) Γ x K.
  Proof.
    intros Hcallback. apply typed_by_update. apply method_update. by apply operation_update.
  Qed.
End Update.
