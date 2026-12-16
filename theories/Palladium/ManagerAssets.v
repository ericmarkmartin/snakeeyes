From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Attributes
  ContextManager Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Ownership Reference RootList Methods
  Size Interop ExceptionStack ContextManager ContextScope.
From SnakeEyes.Palladium Require Import Language Execution Binding Lockstep SequentialWP
  StackWP HandlerAssets Phases PhaseWP PrimitiveJob ManagerControl ManagerStack.

Section Ownership.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation graph := (graph_state γ id).
  Local Notation scopes := (scope_assets γ η).
  Local Notation ticket := (frame_ticket η).
  Local Notation refs := (positional_refs (root γ)).

  Lemma suspend_exit h s (r : api_result Id Id) :
    graph h (pending r) -∗ scopes s ==∗
    graph h None ∗ scopes (exit_stack s r) ∗ suspended ticket s r.
  Proof.
    iIntros "Hg Hs". destruct r as [a|e]; first by iModIntro; iFrame.
    iMod (enter_handler γ id η h s e with "[$Hg $Hs]") as "[[Hg Hs] Hticket]".
    by iModIntro; iFrame.
  Qed.

  (* The original root is recovered from the handled slot. A false
     verdict moves it into the pending indicator. Any replacement
     already has its own pending root, even for the same identity. *)
  Lemma restore_exit h s e verdict :
    graph h (pending verdict) -∗ scopes (push_frame (Some e) s) -∗ ticket s ==∗
    graph h (pending (@resolve_exception Id Id e verdict)) ∗ scopes s.
  Proof.
    iIntros "Hg Hs Ht".
    iMod (pop_handler γ id η h s (pending verdict) (Some e) with "[$Hg $Hs] Ht")
      as "[[Hg Hs] He]".
    iFrame "Hs". by iApply (finish_indicator γ (A:=Id) id h e verdict with "He Hg").
  Qed.

  Lemma loan_arguments h err xs :
    Forall (live h) xs -> graph h err ==∗ graph h err ∗ refs xs.
  Proof.
    iIntros (Hlive) "Hg". iDestruct "Hg" as (rs) "[Hs Hind]".
    iMod (acquire_list_roots _ _ _ _ Hlive with "Hs") as "[Hs Hrefs]".
    iModIntro. iFrame "Hrefs". iExists _. by iFrame.
  Qed.

  Lemma return_arguments h err xs :
    graph h err -∗ refs xs ==∗ graph h err.
  Proof.
    iIntros "Hg Hrefs". iDestruct "Hg" as (rs) "[Hs Hind]".
    iMod (release_list_roots _ _ _ xs with "Hs Hrefs") as "Hs".
    iModIntro. iExists _. by iFrame.
  Qed.
End Ownership.

Section State.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id (λ w _, extra w)).
  Definition managed_runtime s w err :=
    (physical δ core w err ∗ scope_assets γ η s)%I.

  (* Liveness of the three exit arguments is checked in the actual
     post-body heap. The pending indicator additionally roots the
     current exception value in the exceptional case. *)
  Definition exit_inputs_ready {Slot} (model : context_model W Id Slot Id) none :=
    ∀ w (r : api_result Id Id),
      (match r with Raised e => live (heap w) e | _ => True end) ->
      Forall (live (heap w)) (exit_parameters none (exit_args model w r)).
End State.
