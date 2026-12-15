From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result EffectTrace Collections SequenceStorage DictStorage
  DictFactory ProjectedList DictProjection DictionaryClear KeywordExample
  DictProjectionExample DictionaryClearExample.
From SnakeEyes.Iris Require Import CollectionCall DictionaryClear ClearCall.
From SnakeEyes.CAPI Require Import Unary Reference CollectionCall Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ, Countable Id}.
  Local Notation state := (dictionary_world Id).
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable release : Id -> option Id -> state -> state -> Prop.
  Variable m : collection_model state Id Id.
  Local Notation self := (λ w x, is_Some (stored_entries w x)).
  Local Notation clear api := (precise release runtime receiver (clear_entry api)).
  Local Notation keys := (Project Mapping Keys).
  Local Notation lookup := (collect_call m keys).

  Lemma public_spec api :
    clear api -∗ dict_clear_spec (DictionaryClear.model release m) runtime receiver api.
  Proof.
    rewrite dict_clear_spec_equiv. exact (public release m runtime receiver _).
  Qed.

  Lemma wp_after client drop next p x w rows mid out last :
    stored_entries w x = Some rows ->
    (forall after, trace release x w after <-> after = mid) ->
    effect_at (lookup x) mid out last ->
    fntbl_entry client (impl_client_clear_keys drop next) -∗
    clear drop -∗ collect_spec m runtime receiver owned keys next -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ new_ref_result runtime owned out last v }}.
  Proof.
    iIntros (Hrows Hcleared Hkeys) "Hfn Hdrop Hnext Hp Hw".
    iApply (wp_clear_then with "Hfn").
    iEval (rewrite collect_spec_equiv) in "Hnext".
    iPoseProof (wp_after_clear runtime receiver owned (allowed m keys)
      lookup self (trace release) (clear_entry drop) next p x w
      (ex_intro _ rows Hrows) (λ _ _, I) with "Hdrop Hnext Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (_) "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r after Hstep) "H".
    by apply (cleared_at lookup (trace release) x w mid out last Hcleared Hkeys)
      in Hstep as [-> ->].
  Qed.
End Clients.

Section Reentry.
  Context `{!refinedcG Σ}.
  Variable runtime : dictionary_world nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Local Notation clear api := (precise retiring runtime receiver (clear_entry api)).
  Local Notation keys m := (collect_spec m runtime receiver owned (Project Mapping Keys)).

  Lemma wp_refill client drop next p :
    fntbl_entry client (impl_client_clear_keys drop next) -∗
    clear drop -∗ keys routes next -∗ receiver p 14%nat -∗ runtime initial None -∗
    WP call_ptr client p {{ v, receiver p 14%nat ∗ optional_ref owned (Some 19%nat) v ∗
      runtime projected None }}.
  Proof.
    exact (wp_after runtime receiver owned retiring routes client drop next p 14%nat
      initial [(10,12);(11,14)]%nat restored _ _ eq_refl on_return keys_at).
  Qed.

  Lemma wp_refill_exhausted client drop next p :
    fntbl_entry client (impl_client_clear_keys drop next) -∗
    clear drop -∗ keys blocked next -∗ receiver p 14%nat -∗ runtime initial None -∗
    WP call_ptr client p {{ v, receiver p 14%nat ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime restored (Some 15%nat) }}.
  Proof.
    exact (wp_after runtime receiver owned retiring blocked client drop next p 14%nat
      initial [(10,12);(11,14)]%nat restored _ _ eq_refl on_return blocked_at).
  Qed.
End Reentry.
