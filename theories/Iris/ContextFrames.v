From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Contract Reference Ownership ContextManager ExceptionStack
  GraphHandles GraphIndicator GraphRoots ContextScope Realization.

Section Frames.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation thread := (thread_state γ id η).
  Local Notation ticket := (frame_ticket η).
  Local Notation slot := (ghost_var ρ 1 (A := option Id)).

  (* The public state hides the multiset of roots. Internal continuations
     retain its value, so a collector can prove exact accounting. *)
  Definition indexed_thread (h : object_heap Id) rs s err :=
    (object_store γ h rs ∗ indicator_root γ id err ∗ handler_control η s ∗
      [∗ list] e ∈ handler_slots s, indicator_root γ id e)%I.

  Lemma open_thread h s err :
    thread h s err ⊣⊢ ∃ rs, indexed_thread h rs s err.
  Proof.
    iSplit.
    - iIntros "(Hg & Hs & Hr)". iDestruct "Hg" as (rs) "[Ho He]".
      iExists rs. by iFrame.
    - iDestruct 1 as (rs) "(Ho & He & Hs & Hr)". iFrame "Hs Hr". iExists rs. by iFrame.
  Qed.

  (* Moving the body error into the new handler clears the pending
     indicator. Its previous stack ticket stays with the interpreter. *)
  Definition begin_handler : binding Σ Id unit.
  Proof.
    refine {| run := λ e Φ, (∃ h rs s, indexed_thread h rs s (Some e) ∗ slot (Some e) ∗
      (indexed_thread h rs (push_frame (Some e) s) None -∗ slot None -∗ ticket s -∗ Φ tt))%I |}.
    iIntros (e Φ Ψ) "H Hk". iDestruct "H" as (h rs s) "(Ht & Hv & H)".
    iExists h, rs, s. iFrame. iIntros "Ht Hv Hs". iApply "Hk". by iApply ("H" with "Ht Hv Hs").
  Defined.

  Lemma realize_begin_handler : realizable begin_handler.
  Proof.
    iIntros (e Φ) "H". iDestruct "H" as (h rs s) "((Ho & He & Hc & Hr) & Hv & Hk)".
    iMod (push_control _ _ (Some e) with "Hc") as "[Hc Hs]".
    iMod (ghost_var_update None with "Hv") as "Hv".
    iModIntro. iExists tt. iApply ("Hk" with "[Ho He Hc Hr] Hv Hs").
    rewrite /indexed_thread /handler_slots big_sepL_cons. by iFrame.
  Qed.

  Local Notation verdict := (api_result bool Id).
  Definition resolved (e : Id) (v : verdict) := pending_error (@resolve_exception unit Id e v).

  Definition restored_roots (e : Id) (v : verdict) (rs : gmultiset Id) :=
    match v with Returned false => rs | _ => rs ∖ {[+ e +]} end.

  Definition restore_handler : binding Σ (Id * verdict) unit.
  Proof.
    refine {| run := λ a Φ, (∃ h rs s, ticket s ∗
      indexed_thread h rs (push_frame (Some a.1) s) (pending_error a.2) ∗ slot (pending_error a.2) ∗
      (indexed_thread h (restored_roots a.1 a.2 rs) s (resolved a.1 a.2) -∗ slot (resolved a.1 a.2) -∗ Φ tt))%I |}.
    iIntros ([e v] Φ Ψ) "H Hk". iDestruct "H" as (h rs s) "(Hs & Ht & Hv & H)".
    iExists h, rs, s. iFrame. iIntros "Ht Hv". iApply "Hk". by iApply ("H" with "Ht Hv").
  Defined.

  Lemma realize_restore_handler : realizable restore_handler.
  Proof.
    iIntros ([e v] Φ) "H". iDestruct "H" as (h rs s) "(Hs & Ht & Hv & Hk)".
    iEval (rewrite /indexed_thread /handler_slots big_sepL_cons) in "Ht".
    iDestruct "Ht" as "(Ho & Hnext & Hc & He & Hr)".
    iMod (pop_control with "Hc Hs") as "Hc".
    iMod (ghost_var_update (resolved e v) with "Hv") as "Hv".
    iAssert (|==> object_store γ h (restored_roots e v rs) ∗
      indicator_root γ id (resolved e v))%I with "[Ho He Hnext]" as ">[Ho Hnext]".
    { destruct v as [[]|r]; [|by iFrame|];
        iMod (root_release with "Ho He") as "Ho"; by iFrame. }
    iModIntro. iExists tt. iApply ("Hk" with "[Ho Hnext Hc Hr] Hv"). by iFrame.
  Qed.

  Definition discard_temporary : binding Σ Id unit.
  Proof.
    refine {| run := λ x Φ, run (graph_drop γ) (Some x) Φ |}.
    iIntros (x Φ Ψ) "H Hk". by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_discard : realizable discard_temporary.
  Proof. intros x Φ. apply (realize_drop γ (Some x)). Qed.

  Definition finish_context : binding Σ (Id * Id * verdict) unit.
  Proof.
    refine {| run := λ a Φ, run discard_temporary a.1.1
      (λ _, run restore_handler (a.1.2,a.2) Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_finish : realizable finish_context.
  Proof.
    iIntros ([[f e] v] Φ) "H". iMod (realize_discard f _ with "H") as (_) "H".
    by iApply (realize_restore_handler (e,v)).
  Qed.

  Context {W : Type}.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.

  Definition frame_resources s w :=
    (handler_control η s ∗ ([∗ list] err ∈ handler_slots s, indicator_root γ id err) ∗ extra w)%I.
  Definition manager_state s := indicator_runtime γ ρ heap (frame_resources s).

  Lemma manager_thread s w err :
    manager_state s w err ⊣⊢ thread (heap w) s err ∗ slot err ∗ extra w.
  Proof.
    iSplit.
    - iIntros "(Hg & Hv & Hs & Hr & Hx)". by iFrame.
    - iIntros "((Hg & Hs & Hr) & Hv & Hx)". by iFrame.
  Qed.

  Lemma run_begin_handler s w e :
    manager_state s w (Some e) -∗ run begin_handler e (λ _,
      ticket s ∗ manager_state (push_frame (Some e) s) w None)%I.
  Proof.
    rewrite manager_thread open_thread. iIntros "(Ht & Hv & Hx)".
    iDestruct "Ht" as (rs) "Ht".
    iExists (heap w), rs, s. iFrame "Ht Hv". iIntros "Ht Hv Hs".
    rewrite manager_thread open_thread. iFrame "Hv Hs Hx". by iExists rs.
  Qed.

  Lemma run_restore_handler s w e v :
    ticket s -∗ manager_state (push_frame (Some e) s) w (pending_error v) -∗
    run restore_handler (e,v) (λ _, manager_state s w (resolved e v)).
  Proof.
    rewrite manager_thread open_thread. iIntros "Hs (Ht & Hv & Hx)".
    iDestruct "Ht" as (rs) "Ht".
    iExists (heap w), rs, s. iFrame "Hs Ht Hv". iIntros "Ht Hv".
    rewrite manager_thread open_thread. iFrame "Hv Hx". by iExists _.
  Qed.

  Lemma run_temporary s w err x :
    root γ x -∗ manager_state s w err -∗
    run discard_temporary x (λ _, manager_state s w err).
  Proof.
    iIntros "Hx [Hg Hr]". iDestruct "Hg" as (rs) "[Hs He]".
    iApply (run_drop with "Hs Hx"). iIntros "Hs".
    iFrame "Hr". iExists _. by iFrame.
  Qed.
End Frames.
