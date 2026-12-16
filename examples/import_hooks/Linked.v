From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Text Objects CacheProgram
  HookBody HookProgram HookRunner.
From SnakeEyes.Iris Require Import Ownership RegisteredReply RegisteredResult CountedTransition
  RegisteredHook HookRunner.
From SnakeEyes.CAPI Require Import Unary Reference AsciiConversion HookBody ObjectKnown.
From SnakeEyes.Examples.ImportHooks Require Import Code.

Section Agreement.
  Context `{!refinedcG Σ, Countable Id} {S : Type}.
  Variable c : callbacks S Id.
  Variable runtime : S -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable client api : loc.
  Variable decode : text -> EffectProgram.program S Id Id.
  Local Notation m := (public c).
  Local Notation convert := (λ a,related (decode a)).

  Definition object_calls :=
    (fntbl_entry client (impl_client_import api) ∗
     object_entry runtime receiver owned m api)%I.
  Definition bytes_calls :=
    (fntbl_entry client (impl_client_import_bytes api) ∗
     byte_entry runtime owned m convert api)%I.

  Lemma wp_reply p key s out next :
    run_import c key s = (out,next) ->
    object_calls -∗ receiver p key -∗ runtime s None -∗
    WP call_ptr client p {{ v,receiver p key ∗ new_ref_result runtime owned out next v }}.
  Proof.
    iIntros (Hnext) "[Hfn Hapi] Hp Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_object_program runtime receiver owned (call_ptr api) (import_name m)
      p key (run_import c key) s out next (import_ok c key) Hnext with "Hapi Hp Hw").
  Qed.

  Lemma wp_bytes p input s out next :
    run_bytes c decode input s = (out,next) ->
    bytes_calls -∗ name p input -∗ runtime s None -∗
    WP call_ptr client p.1 {{ v,name p input ∗ new_ref_result runtime owned out next v }}.
  Proof.
    iIntros (Hnext) "[Hfn Hapi] Hp Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_object_program runtime name owned (λ a,call_ptr api a.1)
      (import_bytes m convert) p input (run_bytes c decode input) s out next
      (bytes_ok c decode input) Hnext with "Hapi Hp Hw").
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation stored := (counted γ pool η).
  Local Notation hold := (root γ).
  Local Notation result := (returned γ pool η).

  (* The C loan and runtime state are independent of the logical graph.
     Execute both under the same callback program. The C API hypothesis
     is still required to reason about the generated C calls. *)
  Theorem wp_agree p key s rs out next :
    supported c pool -> run_import c key s = (out,next) ->
    object_calls -∗ receiver p key -∗ runtime s None -∗ hold key -∗ stored s rs None -∗
    WP call_ptr client p {{ v,receiver p key ∗ new_ref_result runtime owned out next v ∗
      hold key ∗ result rs out next }}.
  Proof.
    iIntros (Hsafe Hnext) "Hcalls Hp Hw Hkey Hs".
    iMod (execute c pool γ η key s rs out next Hsafe Hnext with "Hkey Hs") as "Hgraph".
    iPoseProof (wp_reply _ _ _ _ _ Hnext with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ $]". by iFrame.
  Qed.

  Theorem wp_agree_bytes p input s rs out next :
    supported c pool -> ready pool Some decode -> run_bytes c decode input s = (out,next) ->
    bytes_calls -∗ name p input -∗ runtime s None -∗ stored s rs None -∗
    WP call_ptr client p.1 {{ v,name p input ∗ new_ref_result runtime owned out next v ∗
      result rs out next }}.
  Proof.
    iIntros (Hsafe Hd Hnext) "Hcalls Hp Hw Hs".
    iMod (execute_bytes c pool γ η decode input s rs out next Hsafe Hd Hnext
      with "Hs") as "Hgraph".
    iPoseProof (wp_bytes _ _ _ _ _ Hnext with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ $]". by iFrame.
  Qed.
End Agreement.
