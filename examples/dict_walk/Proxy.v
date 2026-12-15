From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result DictWalk DictStorage GraphProxy.
From SnakeEyes.Iris Require Import DictWalk.
From SnakeEyes.CAPI Require Import Unary Reference DictWalk ObjectCall.
From SnakeEyes.Examples.DictWalk Require Import Code Proof.

Section Client.
  Context `{!refinedcG Σ, Countable Id}.
  Local Notation state := (dictionary_world Id).
  Variable config : proxy_config Id.
  Variable base : walk_model state Id Id.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation model := (profile config base).
  Local Notation inputs client api p x w :=
    (fntbl_entry client (impl_client_dict_proxy api) ∗
     dict_proxy_spec model runtime receiver owned api ∗
     receiver p x ∗ runtime w None)%I.
  Local Notation slot := (candidate config).

  Lemma wp_proxy_known client api p x w out :
    plan config w x = out -> inputs client api p x w -∗
    WP call_ptr client p {{ v, receiver p x ∗
      new_ref_result runtime owned out (commit config w x out) v }}.
  Proof.
    iIntros (<-) "(Hfn & Hapi & Hp & Hw)".
    iPoseProof (wp_proxy model runtime receiver owned client api with "Hfn Hapi") as "Hcall".
    iEval (rewrite /dict_proxy_spec /generic_proxy_spec -object_call_equiv) in "Hcall".
    iApply (wp_wand with "(Hcall Hp Hw)"). iIntros (v) "[$ Hpost]".
    iDestruct "Hpost" as (r final Hrun) "Hpost".
    by apply (construct_at config base w x) in Hrun as [-> ->].
  Qed.

  Lemma wp_fresh_proxy client api p x w :
    accepted config w x = true -> GraphProxy.fresh config w ->
    inputs client api p x w -∗
    WP call_ptr client p {{ v, receiver p x ∗
      optional_ref owned (Some slot) v ∗ runtime (install config w x) None ∗
      ⌜rows config (install config w x) slot = stored_entries w x⌝ }}.
  Proof.
    iIntros (Hok Hfree) "Hinputs".
    iPoseProof (wp_proxy_known client api p x w (Returned slot) with "Hinputs") as "Hrun".
    { by rewrite /plan Hok /reserve bool_decide_true. }
    iApply (wp_wand with "Hrun"). iIntros (v) "($ & $ & $)". iPureIntro. apply rows_installed.
  Qed.

  Lemma wp_reject client api p x w :
    accepted config w x = false -> inputs client api p x w -∗
    WP call_ptr client p {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime w (Some (type_error config)) }}.
  Proof.
    intros Hbad. exact (wp_proxy_known client api p x w (Raised (type_error config))
      ltac:(by rewrite /plan Hbad)).
  Qed.

  Lemma wp_exhausted client api p x w :
    accepted config w x = true -> ~GraphProxy.fresh config w -> inputs client api p x w -∗
    WP call_ptr client p {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime w (Some (memory_error config)) }}.
  Proof.
    intros Hok Hused. exact (wp_proxy_known client api p x w (Raised (memory_error config))
      ltac:(by rewrite /plan Hok /reserve bool_decide_false)).
  Qed.
End Client.
