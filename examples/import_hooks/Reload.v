From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects HookProgram HookReload
  ReloadProgram ReloadRunner.
From SnakeEyes.Iris Require Import Ownership Temporary RegisteredResult CountedTransition
  RegisteredReload ReloadRunner.
From SnakeEyes.CAPI Require Import Unary Reference WithTemporary ObjectKnown HookBody HookReload.
From SnakeEyes.Examples.ImportHooks Require Import Code.

Section Clients.
  Context `{!refinedcG Σ, Countable Id} {S : Type}.
  Variable c : callbacks S Id.
  Variable runtime : S -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable client make invoke dec : loc.
  Local Notation m := (public c).
  Local Notation key := (library_key c).
  Local Notation p := (HookProgram.public (imports c)).
  Local Notation entry := (reload_entry runtime receiver owned m invoke).

  Definition direct := (fntbl_entry client (impl_client_reload invoke) ∗ entry)%I.
  Definition calls :=
    (fntbl_entry client (impl_client_import_reload make invoke dec) ∗
     object_entry runtime receiver owned p make ∗ entry ∗
     decref_spec runtime owned (release m) dec ∗ object_loan receiver owned wp_if_precond)%I.

  Lemma wp_direct arg obj s out next :
    run_reload c obj s = (out,next) ->
    direct -∗ receiver arg obj -∗ runtime s None -∗
    WP call_ptr client arg {{ v,receiver arg obj ∗ new_ref_result runtime owned out next v }}.
  Proof.
    iIntros (Hnext) "[Hfn Hapi] Hp Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_object_program runtime receiver owned (call_ptr invoke)
      (reload m) arg obj (run_reload c obj) s out next (reload_ok c obj)
      Hnext with "Hapi Hp Hw").
  Qed.

  Lemma wp_both arg obj s out next :
    run_both c obj s = (out,next) ->
    calls -∗ receiver arg obj -∗ runtime s None -∗
    WP call_ptr client arg {{ v,receiver arg obj ∗ new_ref_result runtime owned out next v }}.
  Proof.
    iIntros (Hnext) "(Hfn & Hfirst & Hreload & Hdec & Hloan) Hp Hw".
    iPoseProof (wp_unary_temporary runtime receiver owned (release m)
      (first c) (reload m) client make invoke dec arg obj s
      with "Hfn Hfirst Hreload Hdec Hloan Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r t Hstep) "Hr".
    apply (both_ok c obj s) in Hstep. rewrite Hnext in Hstep. by destruct Hstep as [-> ->].
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation state := (counted γ pool η).
  Local Notation hold := (root γ).
  Local Notation answer := (returned γ pool η).

  Theorem wp_direct_graph arg obj s rs out next :
    supported c pool -> run_reload c obj s = (out,next) ->
    direct -∗ receiver arg obj -∗ runtime s None -∗ hold key -∗ hold obj -∗ state s rs None -∗
    WP call_ptr client arg {{ v,receiver arg obj ∗ new_ref_result runtime owned out next v ∗
      hold key ∗ hold obj ∗ answer rs out next }}.
  Proof.
    iIntros (Hsafe Hnext) "Hcalls Hp Hw Hkey Hobj Hs".
    iMod (execute c pool γ η obj s rs out next Hsafe Hnext with "[$Hkey $Hobj] Hs")
      as "[[Hkey Hobj] Hr]".
    iPoseProof (wp_direct _ _ _ _ _ Hnext with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ $]". by iFrame.
  Qed.

  Theorem wp_both_graph arg obj s rs out next :
    supported c pool -> run_both c obj s = (out,next) ->
    calls -∗ receiver arg obj -∗ runtime s None -∗ hold key -∗ hold obj -∗ state s rs None -∗
    WP call_ptr client arg {{ v,receiver arg obj ∗ new_ref_result runtime owned out next v ∗
      hold key ∗ hold obj ∗ answer rs out next }}.
  Proof.
    iIntros (Hsafe Hnext) "Hcalls Hp Hw Hkey Hobj Hs".
    iMod (execute_both c pool γ η obj s rs out next Hsafe Hnext with "[$Hkey $Hobj] Hs")
      as "[[Hkey Hobj] Hr]".
    iPoseProof (wp_both _ _ _ _ _ Hnext with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ $]". by iFrame.
  Qed.
End Clients.
