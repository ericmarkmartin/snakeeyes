From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Modules ImportCache RelativeNames
  ImportLevel ImportBytes CacheProgram ImportSurface ByteImportRunner.
From SnakeEyes.Iris Require Import Ownership CountedTransition RegisteredResult ByteImportRunner.
From SnakeEyes.CAPI Require Import Unary Reference AsciiConversion Exception ImportBytes.
From SnakeEyes.Examples.ImportLevel Require Import Code Proof.

Section Agreement.
  Context `{!refinedcG Σ, Countable Id} {S : Type}.
  Variable b : source S Id.
  Variable runtime : S -> option Id -> iProp Σ.
  Variable owned : loc -> Id -> iProp Σ.
  Variable exception_type : S -> Id -> loc.
  Variable top api client occurred drop : loc.
  Local Notation m := (bytes_profile b).
  Local Notation release := (release_value (module_ops (registry (resolution m)))).
  Local Notation final := (RegisteredResult.close (cache_ops (callbacks b))).

  Definition calls :=
    (fntbl_entry top (impl_client_top_bytes api) ∗ bytes_entry m runtime owned api)%I.

  Definition discards :=
    (calls ∗ fntbl_entry client (impl_client_import_indicator occurred drop top) ∗
     decref_spec runtime owned release drop ∗ occurred_spec runtime exception_type occurred)%I.

  Lemma wp_reply arg input s out next :
    lawful b -> allowed b input s -> run_bytes b input s = (out,next) ->
    calls -∗ name arg input -∗ runtime s None -∗
    WP call_ptr top arg.1 {{ v,name arg input ∗ new_ref_result runtime owned out next v }}.
  Proof.
    iIntros (Hlaw Hallowed Hnext) "[Htop Hapi] Hname Hw".
    pose proof (proj1 (input_ok b input s Hlaw) Hallowed) as Hvalid.
    iPoseProof (wp_top_bytes m runtime owned top api arg input s Hvalid with "Htop Hapi Hname Hw")
      as "H". iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r last Hcall) "H".
    apply (request_ok b input s Hlaw Hallowed) in Hcall. rewrite Hnext in Hcall.
    destruct Hcall as [-> ->]. iExact "H".
  Qed.

  Lemma wp_indicator arg input s out next :
    lawful b -> allowed b input s -> run_bytes b input s = (out,next) ->
    discards -∗ name arg input -∗ runtime s None -∗
    WP call_ptr client arg.1 {{ v,name arg input ∗
      ⌜indicator_value exception_type (final out next) (pending out) v⌝ ∗
      runtime (final out next) (pending out) }}.
  Proof.
    iIntros (Hlaw Hallowed Hnext) "([Htop Hapi] & Hfn & Hd & Ho) Hname Hw".
    pose proof (proj1 (input_ok b input s Hlaw) Hallowed) as Hvalid.
    iPoseProof (wp_import_indicator m runtime owned exception_type client occurred drop top api
      arg input s Hvalid with "Hfn Htop Hapi Hd Ho Hname Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r after Hcall) "H".
    apply (closed_ok b input s out next r after Hlaw Hallowed Hnext) in Hcall as [-> ->].
    iExact "H".
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation state := (counted γ pool η).

  Theorem wp_retained arg input s rs out next :
    supported b pool -> allowed b input s -> run_bytes b input s = (out,next) ->
    calls -∗ name arg input -∗ runtime s None -∗ state s rs None -∗
    WP call_ptr top arg.1 {{ v,name arg input ∗ new_ref_result runtime owned out next v ∗
      returned γ pool η rs out next }}.
  Proof.
    iIntros (Hok Hallowed Hnext) "Hcalls Hname Hw Hgraph".
    iMod (execute b pool γ η input s rs out next Hok Hnext with "Hgraph") as "Hr".
    iPoseProof (wp_reply _ _ _ _ _ (proj2 (proj2 Hok)) Hallowed Hnext
      with "Hcalls Hname Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ $]". by iFrame.
  Qed.

  (* Both executions close the output after releasing the decoded
     name, with no net change to the ordinary reference ledger. *)
  Theorem wp_closed arg input s rs out next :
    supported b pool -> allowed b input s -> run_bytes b input s = (out,next) ->
    discards -∗ name arg input -∗ runtime s None -∗ state s rs None -∗
    WP call_ptr client arg.1 {{ v,name arg input ∗
      ⌜indicator_value exception_type (final out next) (pending out) v⌝ ∗
      runtime (final out next) (pending out) ∗ state (final out next) rs (pending out) }}.
  Proof.
    iIntros (Hok Hallowed Hnext) "Hcalls Hname Hw Hgraph".
    iMod (execute_closed b pool γ η input s rs out next Hok Hnext with "Hgraph") as "Hr".
    iPoseProof (wp_indicator _ _ _ _ _ (proj2 (proj2 Hok)) Hallowed Hnext
      with "Hcalls Hname Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $)". by iFrame.
  Qed.
End Agreement.
