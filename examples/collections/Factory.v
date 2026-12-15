From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Collections DictWalk DictStorage DictFactory.
From SnakeEyes.CAPI Require Import Unary Reference Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ, Countable Id}.
  Variable cfg : config Id.
  Variable runtime : dictionary_world Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation factory := (model cfg).
  Local Notation output w src :=
    (new_ref_result runtime owned (reserve cfg w src) (finish cfg w src)).

  Lemma wp_new client api w :
    fntbl_entry client (impl_client_dict_new api) -∗
    dict_new_spec factory runtime owned api -∗ runtime w None -∗
    WP Call (Val client) [] {{ output w None }}.
  Proof.
    iIntros "Hfn Hapi Hw".
    iPoseProof (wp_dict_new_client factory runtime owned client api w
      with "Hfn Hapi Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out last Hstep) "H". by apply new_at in Hstep as [-> ->].
  Qed.

  Lemma wp_copy client api p x w xs :
    stored_cells w x = Some xs ->
    fntbl_entry client (impl_client_dict_copy api) -∗
    collect_spec factory runtime receiver owned DictCopy api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ output w (Some x) v }}.
  Proof.
    iIntros (Hxs) "Hfn Hapi Hp Hw".
    have Hallowed : allowed factory DictCopy w x by
      exists (live_entries xs); apply stored_positions_agree.
    iPoseProof (wp_collect_client factory runtime receiver owned DictCopy
      client api p x w Hallowed with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out last Hstep) "H". by apply copy_at in Hstep as [-> ->].
  Qed.

  Lemma wp_shallow client api p x w xs y :
    stored_cells w x = Some xs ->
    reserve cfg w (Some x) = Returned y ->
    fntbl_entry client (impl_client_dict_copy api) -∗
    collect_spec factory runtime receiver owned DictCopy api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ optional_ref owned (Some y) v ∗
      runtime (finish cfg w (Some x)) None ∗
      ⌜x ≠ y /\ exact cfg (finish cfg w (Some x)) y = true /\
        stored_cells (finish cfg w (Some x)) x = Some xs /\
        stored_entries (finish cfg w (Some x)) y = Some (live_entries xs)⌝ }}.
  Proof.
    iIntros (Hxs Hout) "Hfn Hapi Hp Hw".
    iPoseProof (wp_copy client api p x w xs Hxs with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iEval (rewrite Hout) in "H". iDestruct "H" as "[$ $]".
    destruct (copy_shape _ _ _ _ Hout) as (cs & Hcs & Hne & _ & _ & Hshape).
    rewrite Hxs in Hcs. injection Hcs as <-. by iPureIntro.
  Qed.
End Clients.
