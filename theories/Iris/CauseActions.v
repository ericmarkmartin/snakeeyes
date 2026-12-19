From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ExceptionFields ContextEdge CacheProgram
  ContextActions CauseActions.
From SnakeEyes.Iris Require Import Contract Ownership SequenceCalls Realization RealizeCalls
  RegisteredContext ExceptionFields ExceptionSlot BaselineSlot.
Require SnakeEyes.Iris.ContextHook.

Section Cause.
  Context `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (frame Id * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable hook : Id.
  Variable context : option Id.
  Local Notation src := (owner site).
  Local Notation state := (storage γ η site current).
  Local Notation get_context := (BaselineSlot.read site γ η current (λ _,context)).
  Local Notation get_cause := (getter γ η site current).
  Local Notation set_cause := (ContextHook.set γ η site hook).
  Local Notation drop := (ContextHook.drop γ η site hook).

  Definition transfer := sequence_calls get_context set_cause id pair.

  (* The getter issues a root while the original context edge remains
     in the baseline. The setter consumes precisely this occurrence. *)
  Theorem run_transfer w rs err :
    supports site context ->
    state w rs err -∗ run transfer src
      (λ _,state (after site hook w context rs err) rs err).
  Proof.
    iIntros (Hcontext) "Hw".
    iPoseProof (run_read site γ η current (λ _,context) w rs err Hcontext
      with "Hw") as "H".
    iApply (run_calls get_context set_cause id pair src with "H").
    iIntros (v) "(-> & Hx & Hw)".
    by iApply (ContextHook.run_set with "Hw Hx").
  Qed.

  Lemma realize_transfer : realizable transfer.
  Proof. apply realize_calls; [apply realize_read|apply ContextHook.realize_set]. Qed.

  Variable data : metadata Id.
  Local Notation fields := (CauseActions.model site hook data context).
  Local Notation slot := (Link Cause).
  Local Notation runtime := (ExceptionSlot.visible γ η site fields slot).
  Local Notation recv := (ExceptionSlot.receiver γ site).
  Local Notation ref := (ExceptionSlot.reference γ).

  Lemma identifies : ExceptionSlot.identifies site fields.
  Proof. intros w e. rewrite CauseActions.identifies. by intros [= <-]. Qed.

  Theorem get_context_api :
    supports site context -> ⊢ getter_spec fields runtime recv ref (Link ContextLink) get_context.
  Proof.
    intros Hctx. exact (BaselineSlot.get_ok γ η site fields slot (Link ContextLink)
      identifies (λ _,Hctx)).
  Qed.

  Theorem get_cause_api : ⊢ getter_spec fields runtime recv ref slot get_cause.
  Proof. exact (ExceptionSlot.get_ok γ η site fields slot identifies). Qed.

  (* Publication also sets suppress_context. The active field,
     temporary roots and hook actions are the same as for context. *)
  Theorem set_cause_api : ⊢ set_link_spec fields runtime recv ref Cause set_cause.
  Proof.
    iApply (ExceptionSlot.set_ok γ η site fields slot write drop Cause eq_refl
      identifies with "[]").
    - intros w v _. apply CauseActions.commits.
    - iApply (ContextHook.releasing γ η site hook data).
  Qed.

  Theorem run_public w err :
    supports site context ->
    recv src src -∗ runtime w err -∗ run transfer src (λ _,recv src src ∗
      ∃ t,⌜replace fields slot src context w err t ∧
        suppressed fields t src = true ∧ linked fields ContextLink t src = context⌝ ∗
        runtime t err)%I.
  Proof.
    iIntros (Hctx) "Hr Hw".
    iPoseProof (get_context_api Hctx) as "#Hget". iPoseProof set_cause_api as "#Hset".
    iPoseProof (ExceptionFields.run_transfer fields runtime recv ref ContextLink Cause
      get_context set_cause src src src w err (CauseActions.identifies site hook data context w)
      with "Hget Hset Hr Hw") as "H".
    iApply (run_wand transfer with "H"). iIntros (_) "[$ H]".
    iDestruct "H" as (t Hstep) "Hw". iExists t. iFrame. iPureIntro.
    split; first done. by apply (CauseActions.return_flag site hook data context w err context t).
  Qed.
End Cause.
