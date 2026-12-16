From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Text CacheProgram CacheBuilder
  BuilderSuccess NamespaceProgram ExecProgram CompilerStages CompilerProgram PathProgram
  ModulePublish PublishProgram.
From SnakeEyes.Iris Require Import Ownership ResultLoan LoanFrame CountedTransition RegisteredResult
  NamespaceProgram ExecProgram ByteProgram PublishProgram ImportExecution.
From SnakeEyes.CAPI Require Import Binary AsciiConversion Reference Compilation
  ImportExecution ByteBinding PublishBinding.
From SnakeEyes.Examples.ImportExecution Require Import Code Proof.
Require SnakeEyes.Examples.ImportExecution.Execution.

Section Agreement.
  Context `{!refinedcG Σ, Countable Id} {S T : Type}.
  Variable c : CompilerProgram.callbacks S Id T.
  Variable e : PathProgram.callbacks S Id.
  Variable valid : world S Id -> Id -> Prop.
  Variable runtime : world S Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable client make invoke drop : loc.
  Local Notation obj := (PathProgram.objects e).
  Local Notation init := (setup obj).
  Local Notation b := (NamespaceProgram.cache init).
  Local Notation m := (PublishProgram.counted c e).
  Local Notation callback := (PublishProgram.run c e).
  Local Notation reply := (Execution.reply runtime owned).

  Definition services :=
    (fntbl_entry client (impl_client_publish invoke make drop) ∗
     make_api m runtime owned make ∗
     compact (module_ops m) valid runtime receiver owned NoPaths invoke ∗
     decref_spec runtime owned (release_code m) drop ∗ loan receiver owned)%I.

  Lemma wp_outcome h q (a : inputs) s rs out t :
    initializes b -> keeps_module b -> decodes b -> ready m valid -> callback a s = (out,t) ->
    services -∗ name h a.1 -∗ name q a.2 -∗ runtime (s,rs) None -∗
    WP call_pair client h.1 q.1 {{ v,name h a.1 ∗ name q a.2 ∗ reply rs out t v }}.
  Proof.
    iIntros (Hinit Hkeep Hdecode Hready Hrun) "(Hfn & Hmake & Hinvoke & Hdrop & Hloan) Hs Hn Hw".
    destruct a as [source key].
    iPoseProof (wp_publish_dispatch runtime receiver owned m valid client make invoke drop h q
      source key (s,rs) Hready with "Hfn Hmake Hinvoke Hdrop Hloan Hs Hn Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r last Hstep) "H".
    apply (exact_counted c e _ _ _ _ _ Hinit Hkeep Hdecode Hrun) in Hstep as [-> ->]. done.
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable table : Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Variable bytes : text -> iProp Σ.
  Local Notation resources := (kept (root γ table) (together bytes bytes)).
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation result := (returned γ pool η).

  (* A model execution and a client linked to services respecting the
     counted contracts finish with the same callback state. Their
     original reference multisets may be unrelated. *)
  Theorem wp_both h q (a : inputs) s rs other out t :
    supported c e table pool -> ready m valid -> callback a s = (out,t) ->
    services -∗ name h a.1 -∗ name q a.2 -∗ runtime (s,rs) None -∗
    resources a -∗ store s other None -∗
    WP call_pair client h.1 q.1 {{ v,name h a.1 ∗ name q a.2 ∗ reply rs out t v ∗
      resources a ∗ result other out t }}.
  Proof.
    iIntros (Hsafe Hready Hrun) "Hcall Hs Hn Hw Hroots Hg".
    iMod (PublishProgram.execute c e table pool γ η bytes a s other out t Hsafe Hrun
      with "Hroots Hg") as "[Hroots Hg]".
    have Hs := objects_ok _ _ _ (proj2 Hsafe).
    have Hkeep := NamespaceProgram.survives init table pool (prepared obj table pool Hs).
    iPoseProof (wp_outcome h q a s rs out t (initialized obj table pool Hs) Hkeep
      (names_valid _ _ _ (proj2 Hsafe)) Hready Hrun with "Hcall Hs Hn Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $)". by iFrame.
  Qed.

  Theorem wp_graph_closed h q (a : inputs) s rs other out t :
    supported c e table pool -> ready m valid -> callback a s = (out,t) ->
    services -∗ name h a.1 -∗ name q a.2 -∗ runtime (s,rs) None -∗
    resources a -∗ store s other None -∗
    WP call_pair client h.1 q.1 {{ v,name h a.1 ∗ name q a.2 ∗ reply rs out t v ∗
      resources a ∗ store (close (CacheBuilder.callbacks b) out t) other (pending out) }}.
  Proof.
    iIntros (Hsafe Hready Hrun) "Hcall Hs Hn Hw Hroots Hg".
    iPoseProof (wp_both h q a s rs other out t Hsafe Hready Hrun
      with "Hcall Hs Hn Hw Hroots Hg") as "H".
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $ & Hr)".
    by iApply (release_root (CacheBuilder.callbacks b) γ pool η other out t with "Hr").
  Qed.
End Agreement.
