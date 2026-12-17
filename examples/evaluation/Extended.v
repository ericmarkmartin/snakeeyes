From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects CacheProgram CacheLedger
  Evaluation ExtendedStages ExtendedLedger.
From SnakeEyes.CAPI Require Import Reference Evaluation ExtendedBinding.
From SnakeEyes.Examples.Evaluation Require Import Code Proof.

Section Dispatch.
  Context `{!refinedcG Σ} {W A O E : Type}.
  Variable p : profile W A O E.
  Variable valid : W -> request O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable client api : loc.
  Local Notation args := (extended_input receiver).

  Definition services := (fntbl_entry client (impl_client_extended api) ∗
    compact_extended runtime receiver owned p valid api)%I.

  Lemma wp_run arg env params w :
    valid w (env,params) ->
    services -∗ args arg env params -∗ runtime w None -∗
    WP call_extended client arg {{ v,args arg env params ∗ ∃ out t,
      ⌜evaluate p (env,params) w out t⌝ ∗
      optional_ref owned (encode_result id None out).1 v ∗ runtime t (pending out) }}.
  Proof.
    iIntros (Hv) "[Hfn Hapi] Harg Hw".
    iPoseProof (wp_extended_dispatch runtime receiver owned p valid client api
      with "Hfn Hapi") as "Hclient".
    by iApply (wp_selected_extended runtime receiver owned p valid client arg env params w
      Hv with "Hclient Harg Hw").
  Qed.
End Dispatch.

Section Accounting.
  Context `{!refinedcG Σ, Countable Id} {S A : Type}.
  Variable p : profile S A Id Id.
  Variable q : profile (world S Id) A Id Id.
  Variable valid : world S Id -> request Id -> Prop.
  Variable runtime : world S Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable client api : loc.
  Local Notation args := (extended_input receiver).
  Local Notation entries := (services q valid runtime receiver owned client api).

  Definition reply rs out t v :=
    (optional_ref owned (encode_result id None out).1 v ∗
      runtime (t,register rs (issued id out)) (pending out))%I.

  (* No uniqueness assumption on callbacks. The additional ordinary
     root is determined by the selected outcome on this execution. *)
  Theorem wp_counted arg env params s rs :
    links p q -> valid (s,rs) (env,params) ->
    entries -∗ args arg env params -∗ runtime (s,rs) None -∗
    WP call_extended client arg {{ v,args arg env params ∗ ∃ out t,
      ⌜evaluate p (env,params) s out t⌝ ∗ reply rs out t v }}.
  Proof.
    iIntros (Hlink Hv) "Hentry Harg Hw".
    iPoseProof (wp_run q valid runtime receiver owned client api arg env params
      (s,rs) Hv with "Hentry Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hr]".
    iDestruct "Hr" as (out [t ts] Ho) "[Href Hw]".
    have Hledger := track_evaluate p q Hlink (env,params) s rs out t ts.
    rewrite right_id frame_register in Hledger. apply Hledger in Ho as [Ho ->].
    iExists out,t. by iFrame.
  Qed.

  Theorem wp_outcome arg env params s rs out t :
    links p q -> valid (s,rs) (env,params) ->
    (∀ r u,evaluate p (env,params) s r u -> r = out ∧ u = t) ->
    entries -∗ args arg env params -∗ runtime (s,rs) None -∗
    WP call_extended client arg {{ v,args arg env params ∗ reply rs out t v }}.
  Proof.
    iIntros (Hlink Hv Hknown) "Hentry Harg Hw".
    iPoseProof (wp_counted arg env params s rs Hlink Hv with "Hentry Harg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hr]".
    iDestruct "Hr" as (r u Hr) "H". by destruct (Hknown r u Hr) as [-> ->].
  Qed.
End Accounting.
