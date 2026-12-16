From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Text Objects Tracing CacheProgram
  CacheScene HookProgram NoticeProgram NoticeScene NoticeSchedule.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedTransition
  RegisteredStart RegisteredResult RegisteredNotice NoticeExample.
From SnakeEyes.CAPI Require Import Unary Reference AsciiConversion HookWarning ObjectKnown.
From SnakeEyes.Examples.ImportHooks Require Import Code.
Require SnakeEyes.Runtime.ReloadScene.

Section Calls.
  Context `{!refinedcG Σ, Countable Id} {S : Type}.
  Variable c : callbacks S Id.
  Variable runtime : S -> option Id -> iProp Σ.
  Variable owned : loc -> Id -> iProp Σ.
  Variable client api : loc.
  Local Notation key := (warnings c).

  Definition calls :=
    (fntbl_entry client (impl_client_no_block api) ∗
     warning_entry runtime owned (public (imports c)) (announce c (report c) key)
       (λ raw,related (NoticeProgram.decode c raw)) api)%I.

  Lemma wp_reply p raw s out t :
    NoticeProgram.run c raw s = (out,t) ->
    calls -∗ name p raw -∗ runtime s None -∗
    WP call_ptr client p.1 {{ v,name p raw ∗ new_ref_result runtime owned out t v }}.
  Proof.
    iIntros (Hnext) "[Hfn Hapi] Hp Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_object_program runtime name owned (λ a,call_ptr api a.1) (ordinary c)
      p raw (NoticeProgram.run c raw) s out t (run_ok c raw) Hnext with "Hapi Hp Hw").
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.

  Theorem wp_graph p raw s rs out t :
    supported c pool -> NoticeProgram.run c raw s = (out,t) ->
    calls -∗ name p raw -∗ runtime s None -∗
    root γ key -∗ counted γ pool η s rs None -∗
    WP call_ptr client p.1 {{ v,name p raw ∗ new_ref_result runtime owned out t v ∗
      root γ key ∗ returned γ pool η rs out t }}.
  Proof.
    iIntros (Hsafe Hnext) "Hcalls Hp Hw Hkey Hs".
    iMod (execute c pool γ η raw s rs out t Hsafe Hnext with "Hkey Hs") as "Hgraph".
    iPoseProof (wp_reply _ _ _ _ _ Hnext with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ $]". by iFrame.
  Qed.
End Calls.

Section Cases.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (NoticeScene.state * option nat)}.
  Variable runtime : NoticeScene.state -> option nat -> iProp Σ.
  Variable owned : loc -> nat -> iProp Σ.
  Variable client api : loc.
  Local Notation pool := ReloadScene.pool.
  Local Notation initial := ({[+ warning_key +]} : gmultiset nat).
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation state γ η := (counted γ pool η).
  Local Notation code k := (calls (fixture k) runtime owned client api).
  Local Notation reply := (new_ref_result runtime owned).

  Theorem wp_case k p :
    code k -∗ name p (input k) -∗ runtime start None -∗
    WP call_ptr client p.1 {{ v,name p (input k) ∗ reply (outcome k) (final k) v ∗
      ∃ γ η, facts γ ∗ root γ warning_key ∗ returned γ pool η initial (outcome k) (final k) }}.
  Proof.
    iIntros "Hcalls Hp Hw".
    iMod (start_one pool start warning_key ReloadScene.closed_pool key_live)
      as (γ η) "(Hfacts & Hkey & Hs)".
    iPoseProof (wp_graph (fixture k) runtime owned client api pool γ η p (input k)
      start initial (outcome k) (final k) (supported_case k) (recorded k)
      with "Hcalls Hp Hw Hkey Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iExists γ,η. by iFrame.
  Qed.

  Corollary wp_finalizer p :
    code Finalizer -∗ name p (input Finalizer) -∗ runtime start None -∗
    WP call_ptr client p.1 {{ v,name p (input Finalizer) ∗
      optional_ref owned (Some replacement) v ∗ runtime (final Finalizer) None ∗
      ⌜history (final Finalizer) =
        resolved ++ [Drop library None;Display handler;Drop handler None] ++ decoded after_hook⌝ ∗
      ∃ γ η, facts γ ∗ root γ warning_key ∗ root γ replacement ∗
        state γ η (final Finalizer) (initial ⊎ {[+ replacement +]}) None }}.
  Proof.
    iIntros "Hcalls Hp Hw". iPoseProof (wp_case Finalizer p with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & [$ $] & H)".
    iSplit; [iPureIntro; apply released_before_lookup|iExact "H"].
  Qed.

  (* The invalid C string cannot mask the exception from display. *)
  Corollary wp_display_error p :
    code BrokenDisplay -∗ name p (input BrokenDisplay) -∗ runtime start None -∗
    WP call_ptr client p.1 {{ v,name p (input BrokenDisplay) ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime (final BrokenDisplay) (Some init_error) ∗
      ⌜Decode ∉ history (final BrokenDisplay)⌝ ∗
      ∃ γ η, facts γ ∗ root γ warning_key ∗ state γ η (final BrokenDisplay) initial (Some init_error) }}.
  Proof.
    iIntros "Hcalls Hp Hw". iPoseProof (wp_case BrokenDisplay p with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & [$ $] & H)".
    iSplit; first by iPureIntro; apply no_decode; right; right; right.
    iDestruct "H" as (γ η) "(Hfacts & Hkey & [_ Hs])".
    iExists γ,η. by iFrame.
  Qed.
End Cases.
