From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ExceptionFields ContextEdge CacheProgram
  ContextActions.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Realization
  Loan Argument RealizeHint RealizePublication RegisteredContext ExceptionFields ContextField ContextActions.

Section Hook.
  Context `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (frame Id * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable hook : Id.
  Local Notation src := (owner site).
  Local Notation state := (storage γ η site current).
  Local Notation held := (accepted_ref (root γ)).
  Local Notation plain := (quiet γ η site).
  Local Notation again := (finalize γ η site).
  Local Notation install := (swap γ η site current write).

  (* Choose against the ledger after publication. The root to be
     released stays available throughout the finalizer. *)
  Definition route : binding Σ Id (Id * bool).
  Proof.
    refine {| run := λ x Φ,(∃ w rs err,root γ x ∗ state w (register rs (Some x)) err ∗
      (root γ x -∗ state w (register rs (Some x)) err -∗
        Φ (x,fires site hook x w rs err)))%I |}.
    iIntros (x Φ Ψ) "H Hk". iDestruct "H" as (w rs err) "(Hx & Hw & H)".
    iExists w,rs,err. iFrame. iIntros "Hx Hw". by iApply ("Hk" with "(H Hx Hw)").
  Defined.

  Lemma realize_route : realizable route.
  Proof.
    iIntros (x Φ) "H". iDestruct "H" as (w rs err) "(Hx & Hw & H)".
    iModIntro. iExists (x,fires site hook x w rs err). by iApply ("H" with "Hx Hw").
  Qed.

  Definition branch : binding Σ (Id * bool) unit :=
    dependent_binding (λ p : Id * bool, reindex_binding (if p.2 then again else plain) fst).
  Definition drop := loan_binding route branch.
  Definition set := loan_binding install (optional_binding drop identity_binding).

  Theorem run_drop x w rs err :
    root γ x -∗ state w (register rs (Some x)) err -∗
    run drop x (λ _,state (Runtime.ContextActions.finish site hook x w rs err) rs err).
  Proof.
    iIntros "Hx Hw". iExists w,rs,err. iFrame. iIntros "Hx Hw".
    rewrite /Runtime.ContextActions.finish. destruct (fires site hook x w rs err).
    - by iApply (run_finalize with "Hx Hw").
    - by iApply (run_quiet with "Hx Hw").
  Qed.

  Theorem realize_drop : realizable drop.
  Proof.
    apply realize_loan; first apply realize_route.
    intros [x []] Φ; [exact (realize_finalize γ η site x Φ)|exact (realize_quiet γ η site x Φ)].
  Qed.

  Theorem run_set w rs err v :
    state w (register rs v) err -∗ held v -∗
    run set (src,v) (λ _,state (after site hook w v rs err) rs err).
  Proof.
    iIntros "Hw Hx".
    iPoseProof (run_swap γ η site current write w rs err v eq_refl with "Hw Hx") as "H".
    iApply (run_wand install with "H"). iIntros (u) "(-> & Hu & Hw)".
    rewrite /after. destruct (current w) as [x|]; last done.
    by iApply (run_drop with "Hu Hw").
  Qed.

  Variable data : metadata Id.
  Local Notation fields := (model site hook data).
  Local Notation runtime := (visible γ η site fields).
  Local Notation recv := (ContextField.receiver γ site).
  Local Notation ref := (ContextField.reference γ).

  Lemma identifies : ContextField.identifies site fields.
  Proof. intros w e. rewrite Runtime.ContextActions.identifies. by intros [= <-]. Qed.

  Theorem realize_set : realizable set.
  Proof.
    apply realize_loan; first apply realize_swap.
    apply realize_optional_binding; [apply realize_drop|apply realize_identity].
  Qed.

  Theorem releasing : ⊢ release_spec γ η site fields drop.
  Proof.
    iIntros "!>" (w rs err x) "Hx Hw".
    iPoseProof (run_drop x w rs err with "Hx Hw") as "H".
    iApply (run_wand drop with "H"). iIntros (_) "Hw".
    iExists (Runtime.ContextActions.finish site hook x w rs err). iFrame.
    iPureIntro. apply Runtime.ContextActions.finish_ok.
  Qed.

  Theorem getter_api :
    ⊢ getter_spec fields runtime recv ref (Link ContextLink) (getter γ η site current).
  Proof. exact (get_ok γ η site fields identifies). Qed.

  Theorem setter_api :
    ⊢ set_link_spec fields runtime recv ref ContextLink set.
  Proof.
    iApply (set_ok γ η site fields write drop identifies with "[]").
    - intros w v _. apply Runtime.ContextActions.commits.
    - iApply releasing.
  Qed.
End Hook.
