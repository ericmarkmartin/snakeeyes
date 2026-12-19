From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership Tracing GraphTransition CountedGraph RegisteredRoots
  RegisteredContext ContextField.
From SnakeEyes.CAPI Require Import Unary HandleTable HandleDrop ContextField.
From SnakeEyes.CPython Require Import Retain ReferenceCounts ExceptionFieldCell
  ExceptionFieldPromote ExceptionContextState.

Section Graph.
  Context `{Countable Id, !refinedcG Σ}.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation ptr := (address tab).
  Local Notation counts := (physical_counts ptr (λ _, outside)).

  Lemma field_promotion f x (Q : iProp Σ) :
    can_retain (ptr x) Q -∗ promote_field f (ptr x) Q.
  Proof.
    iIntros "H". have Hnz : ptr x ≠ NULL_loc by intros Heq; apply (nonnull tab x); rewrite Heq.
    rewrite /promote_field. destruct (required_field f); first by iFrame.
    by rewrite decide_False.
  Qed.

  (* A registered field supplies the liveness needed to open the
     target's count, even when that target is the receiver itself. *)
  Lemma wp_graph_field f api e p raw value graph rs :
    (required_field f = true -> is_Some value) ->
    available graph value -> val_to_loc raw = Some (location tab value) ->
    exception_reads f api e -∗ exception_cell p f raw -∗ counts graph rs -∗
    WP call_ptr api p {{ v, ⌜v = raw⌝ ∗ exception_cell p f raw ∗
      counts graph (register rs value) }}.
  Proof.
    iIntros (Hrequired Hlive Hv) "Hapi Hcell Hcounts".
    iApply (wp_exception_get_counted _ _ _ _ _ _ _ Hv with "Hapi Hcell").
    iIntros "Hcell". destruct value as [x|].
    - iApply (field_promotion _ x).
      iDestruct (expose_count _ _ _ _ _ Hlive with "Hcounts") as (n Hn) "[Hword Hback]".
      iExists n. iFrame "Hword". iSplit; first done. iIntros "Hword !>".
      iSplit; first done. iFrame "Hcell". by iApply "Hback".
    - rewrite /promote_field. destruct (required_field f) eqn:Hf.
      + by destruct (Hrequired eq_refl).
      + rewrite decide_True; last done. by iFrame.
  Qed.
End Graph.

Section Read.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation get := (Iris.ContextField.context site m).
  Local Notation physical := (context_physical site m tab outside).
  Local Notation reader := (ContextField.reading γ η site m tab physical (λ _, emp%I)).

  Theorem wp_PyException_GetContext api e w rs err :
    exception_reads (Link ContextLink) api e -∗ reader api w rs err.
  Proof.
    iIntros "Hapi Href [Hs (Hslot & Hlow & Hhigh)]".
    iDestruct "Hslot" as (raw Hv) "Hcell".
    iAssert (⌜available (ContextEdge.heap site (get w)) (get w)⌝)%I as %Hlive.
    { iDestruct "Hs" as "[[Hstore _] _]".
      iDestruct (trace_valid with "Hstore") as %[Hclosed _].
      iPureIntro. destruct (get w); last done. by apply ContextEdge.target. }
    iPoseProof (wp_graph_field tab outside (Link ContextLink) api e _ _ _ _ _
      ltac:(discriminate) Hlive Hv with "Hapi Hcell Hlow") as "Hrun".
    iApply wp_fupd. iApply (wp_wand with "Hrun").
    iIntros (v) "(-> & Hcell & Hlow)".
    iMod (RegisteredContext.read with "Hs") as "[Hs Hheld]". iModIntro.
    iFrame "Href". rewrite context_optional. iSplitL "Hheld"; first by iFrame.
    rewrite /ContextField.state /context_physical register_indicator.
    iFrame "Hs Hlow Hhigh". iExists raw. by iFrame.
  Qed.

  Theorem context_getter api e :
    exception_reads (Link ContextLink) api e -∗
    ContextField.getter γ η site m tab physical (λ _, emp%I) api.
  Proof. iIntros "#Hread !>" (w rs err) "_". by iApply wp_PyException_GetContext. Qed.
End Read.
