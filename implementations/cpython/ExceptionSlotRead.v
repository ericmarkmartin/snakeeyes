From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership Tracing GraphTransition CountedGraph RegisteredRoots
  RegisteredContext.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import Unary Reference HandleTable HandleDrop ExceptionSlot.
From SnakeEyes.CPython Require Import Retain ReferenceCounts ExceptionFieldCell
  ExceptionFieldPromote ExceptionSlotState.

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
  Variable f : field.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Variable row : W -> iProp Σ.
  Local Notation get := (Iris.ExceptionSlot.value site m f).
  Local Notation physical := (slot_physical site m f tab outside row).
  Local Notation current := (ExceptionSlot.state γ η site m f physical).
  Local Notation own := (ExceptionSlot.owned γ tab (λ _, emp%I)).
  Local Notation src := (owner site).
  Local Notation self := (address tab src).
  Local Notation graph w := (ContextEdge.heap site (get w)).

  (* Read either the changing slot, or a second field in the baseline
     record. An extra occurrence is added even if the slots coincide. *)
  Lemma wp_row_read other value api e w rs err :
    (required_field other = true -> is_Some value) ->
    (heap_closed (graph w) -> available (graph w) value) ->
    exception_reads other api e -∗
    (row w -∗ slot_cell site other tab value ∗ (slot_cell site other tab value -∗ row w)) -∗
    own self src -∗ current w rs err -∗
    WP call_ptr api self {{ v, own self src ∗ optional_ref own value v ∗
      current w (register rs value) err }}.
  Proof.
    iIntros (Hrequired Htarget) "Hapi Hopen Href [Hs (Hrow & Hlow & Hhigh)]".
    iDestruct ("Hopen" with "Hrow") as "[Hslot Hback]".
    iDestruct "Hslot" as (raw Hv) "Hcell".
    iAssert (⌜available (graph w) value⌝)%I as %Hlive.
    { iDestruct "Hs" as "[[Hstore _] _]".
      iDestruct (trace_valid with "Hstore") as %[Hclosed _]. by iPureIntro; apply Htarget. }
    iPoseProof (wp_graph_field tab outside other api e _ _ _ _ _
      Hrequired Hlive Hv with "Hapi Hcell Hlow") as "Hrun".
    iApply wp_fupd. iApply (wp_wand with "Hrun").
    iIntros (v) "(-> & Hcell & Hlow)".
    iAssert (row w) with "[Hcell Hback]" as "Hrow".
    { iApply "Hback". iExists raw. by iFrame. }
    iFrame "Href". rewrite slot_optional /ExceptionSlot.state /slot_physical register_indicator.
    iDestruct "Hs" as "[(Hstore & Hvar & Herr) Hfact]".
    destruct value as [x|]; last by iFrame.
    iMod (root_acquire _ _ _ _ Hlive with "Hstore") as "[Hstore Hx]". iModIntro. iFrame. iSplit; first done.
    have Hreg : with_indicator (w, register rs (Some x)).2 err =
      with_indicator rs err ⊎ {[+ x +]} by apply (register_indicator rs err (Some x)).
    by rewrite Hreg.
  Qed.

  Theorem wp_slot_read api e w rs err :
    (required_field f = true -> is_Some (get w)) ->
    exception_reads f api e -∗
    (row w -∗ slot_cell site f tab (get w) ∗ (slot_cell site f tab (get w) -∗ row w)) -∗
    reading γ η site m f tab physical (λ _, emp%I) api w rs err.
  Proof.
    intros Hrequired. apply wp_row_read; first done.
    destruct (get w); last done. apply ContextEdge.target.
  Qed.
End Read.
