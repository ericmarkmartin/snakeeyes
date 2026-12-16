From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram CacheBuilder
  BuilderSuccess NamespaceProgram ModuleMetadata ExecProgram ExecAgreement.
From SnakeEyes.Iris Require Import Ownership LoanFrame CountedTransition RegisteredResult
  NamespaceProgram ModuleMetadata ExecProgram.
From SnakeEyes.CAPI Require Import Reference ImportExecution ExecBinding.
From SnakeEyes.Examples.ImportExecution Require Import Code Proof.

Section Agreement.
  Context `{!refinedcG Σ, Countable Id} {S : Type}.
  Variable c : callbacks S Id.
  Variable valid : world S Id -> Id -> Prop.
  Variable runtime : world S Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable client api : loc.
  Local Notation init := (setup c).
  Local Notation b := (NamespaceProgram.cache init).
  Local Notation m := (ExecProgram.counted c).
  Local Notation callback := (ExecProgram.run c).
  Local Notation services := (fntbl_entry client (impl_client_exec_objects api) ∗
    compact m valid runtime receiver owned api)%I.

  Definition loans (ptrs : loc * loc * loc * loc) (a : request Id) :=
    (receiver ptrs.1.1.1 (name a) ∗ receiver ptrs.1.1.2 (code a) ∗
     live_argument receiver ptrs.1.2 (source a) ∗ live_argument receiver ptrs.2 (cached a))%I.

  Definition reply rs out t := new_ref_result runtime owned out (t,register rs (issued Some out)).

  Lemma wp_outcome ptrs a s rs out t :
    initializes b -> keeps_module b -> valid (s,rs) (code a) -> callback a s = (out,t) ->
    services -∗ loans ptrs a -∗ runtime (s,rs) None -∗
    WP object_call client ptrs {{ v,loans ptrs a ∗ reply rs out t v }}.
  Proof.
    iIntros (Hinit Hkeep Hv Hrun) "[Hfn Hapi] (Hn & Hh & Hp & Hc) Hw".
    destruct a as [[[key co] path] cached],ptrs as [[[n h] src] cp].
    iPoseProof (wp_object_dispatch runtime receiver owned m valid client api
      with "Hfn Hapi") as "H".
    iApply (wp_wand with "[H Hn Hh Hp Hc Hw]").
    { iApply (wp_run m valid runtime receiver owned client n h src cp key co path cached
        (s,rs) Hv with "H Hn Hh Hp Hc Hw"). }
    iIntros (v) "[$ H]". iDestruct "H" as (r last Hstep) "H".
    apply (exact_counted c _ _ _ _ _ Hinit Hkeep Hrun) in Hstep as [-> ->]. done.
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable table : Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation resources := (kept (root γ table) (input (root γ))).
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation result := (returned γ pool η).

  (* The C binding and graph service start with the same callback
     state. Their ordinary references belong to independent callers. *)
  Theorem wp_both ptrs a s rs other out t :
    supported c table pool -> valid (s,rs) (code a) -> callback a s = (out,t) ->
    services -∗ loans ptrs a -∗ runtime (s,rs) None -∗
    resources a -∗ store s other None -∗
    WP object_call client ptrs {{ v,loans ptrs a ∗ reply rs out t v ∗
      resources a ∗ result other out t }}.
  Proof.
    iIntros (Hsafe Hv Hrun) "Hcall Ha Hw Hroots Hg".
    iMod (ExecProgram.execute c table pool γ η a s other out t Hsafe Hrun with "Hroots Hg")
      as "[Hroots Hg]".
    pose proof (NamespaceProgram.survives init table pool (prepared c table pool Hsafe)) as Hkeep.
    iPoseProof (wp_outcome ptrs a s rs out t (initialized c table pool Hsafe) Hkeep Hv Hrun
      with "Hcall Ha Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ $]". by iFrame.
  Qed.

  Theorem wp_graph_closed ptrs a s rs other out t :
    supported c table pool -> valid (s,rs) (code a) -> callback a s = (out,t) ->
    services -∗ loans ptrs a -∗ runtime (s,rs) None -∗
    resources a -∗ store s other None -∗
    WP object_call client ptrs {{ v,loans ptrs a ∗ reply rs out t v ∗
      resources a ∗ store (close (CacheBuilder.callbacks b) out t) other (pending out) }}.
  Proof.
    iIntros (Hsafe Hv Hrun) "Hcall Ha Hw Hroots Hg".
    iPoseProof (wp_both ptrs a s rs other out t Hsafe Hv Hrun with "Hcall Ha Hw Hroots Hg")
      as "H". iApply wp_fupd. iApply (wp_wand with "H").
    iIntros (v) "($ & $ & $ & Hr)".
    by iApply (release_root (CacheBuilder.callbacks b) γ pool η other out t with "Hr").
  Qed.
End Agreement.
