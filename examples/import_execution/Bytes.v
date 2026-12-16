From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Text CacheProgram CacheBuilder
  BuilderSuccess NamespaceProgram ExecProgram PathProgram ByteExecution ByteProgram ByteAgreement.
From SnakeEyes.Iris Require Import Ownership LoanFrame CountedTransition RegisteredResult
  NamespaceProgram ExecProgram ByteExecution ByteProgram ImportExecution.
From SnakeEyes.CAPI Require Import CString AsciiConversion Reference ImportExecution ByteBinding.
From SnakeEyes.Examples.ImportExecution Require Import Code Proof.
Require SnakeEyes.Examples.ImportExecution.Execution.

Definition handles := ((loc * Qp) * loc * (loc * Qp) * (loc * Qp))%type.

Section Agreement.
  Context `{!refinedcG Σ, Countable Id} {S : Type}.
  Variable c : PathProgram.callbacks S Id.
  Variable valid : world S Id -> Id -> Prop.
  Variable runtime : world S Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable form : ImportExecution.paths.
  Variable client api : loc.
  Local Notation obj := (PathProgram.objects c).
  Local Notation init := (setup obj).
  Local Notation b := (NamespaceProgram.cache init).
  Local Notation m := (ByteProgram.counted c).
  Local Notation callback := (ByteProgram.run c).
  Local Notation services := (fntbl_entry client (bytes_client form api) ∗
    compact m valid runtime receiver owned form api)%I.
  Local Notation reply := (Execution.reply runtime owned).

  Definition loans (ptrs : handles) (a : request Id) :=
    (name ptrs.1.1.1 (raw a) ∗ receiver ptrs.1.1.2 (code a) ∗
     optional_cstring_fraction ptrs.1.2 (path a) ∗
     optional_cstring_fraction ptrs.2 (cached a))%I.

  Lemma wp_outcome ptrs a s rs out t :
    initializes b -> keeps_module b -> decodes b ->
    valid (s,rs) (code a) -> allows form (path a) (cached a) -> callback a s = (out,t) ->
    services -∗ loans ptrs a -∗ runtime (s,rs) None -∗
    WP bytes_call form client ptrs {{ v,loans ptrs a ∗ reply rs out t v }}.
  Proof.
    iIntros (Hinit Hkeep Hdecode Hv Ha Hrun) "[Hfn Hapi] (Hn & Hh & Hp & Hc) Hw".
    destruct a as [[[key co] source] cached],ptrs as [[[n h] src] cp].
    iPoseProof (wp_bytes_dispatch runtime receiver owned m valid form client api
      with "Hfn Hapi") as "H".
    iApply (wp_wand with "[H Hn Hh Hp Hc Hw]").
    { iApply (wp_run m valid runtime receiver owned form client n h src cp key co source cached
        (s,rs) Hv Ha with "H Hn Hh Hp Hc Hw"). }
    iIntros (v) "[$ H]". iDestruct "H" as (r last Hstep) "H".
    apply (exact_counted c _ _ _ _ _ Hinit Hkeep Hdecode Hrun) in Hstep as [-> ->]. done.
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable table : Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Variable payload : text -> iProp Σ.
  Local Notation resources := (kept (root γ table) (input payload (root γ))).
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation result := (returned γ pool η).

  (* The independent graph invocation and the generated C client
     agree on the decoded operation, callback effects and result. They
     may start with unrelated frames of already owned references. *)
  Theorem wp_both ptrs a s rs other out t :
    supported c table pool -> valid (s,rs) (code a) -> allows form (path a) (cached a) ->
    callback a s = (out,t) ->
    services -∗ loans ptrs a -∗ runtime (s,rs) None -∗
    resources a -∗ store s other None -∗
    WP bytes_call form client ptrs {{ v,loans ptrs a ∗ reply rs out t v ∗
      resources a ∗ result other out t }}.
  Proof.
    iIntros (Hsafe Hv Ha Hrun) "Hcall Ha Hw Hroots Hg".
    iMod (ByteProgram.execute c table pool γ η payload a s other out t Hsafe Hrun
      with "Hroots Hg") as "[Hroots Hg]".
    have Hs := objects_ok _ _ _ Hsafe.
    have Hkeep := NamespaceProgram.survives init table pool (prepared obj table pool Hs).
    iPoseProof (wp_outcome ptrs a s rs out t (initialized obj table pool Hs) Hkeep
      (names_valid _ _ _ Hsafe) Hv Ha Hrun with "Hcall Ha Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ $]". by iFrame.
  Qed.

  Theorem wp_graph_closed ptrs a s rs other out t :
    supported c table pool -> valid (s,rs) (code a) -> allows form (path a) (cached a) ->
    callback a s = (out,t) ->
    services -∗ loans ptrs a -∗ runtime (s,rs) None -∗
    resources a -∗ store s other None -∗
    WP bytes_call form client ptrs {{ v,loans ptrs a ∗ reply rs out t v ∗
      resources a ∗ store (close (CacheBuilder.callbacks b) out t) other (pending out) }}.
  Proof.
    iIntros (Hsafe Hv Ha Hrun) "Hcall Ha Hw Hroots Hg".
    iPoseProof (wp_both ptrs a s rs other out t Hsafe Hv Ha Hrun with "Hcall Ha Hw Hroots Hg")
      as "H". iApply wp_fupd. iApply (wp_wand with "H").
    iIntros (v) "($ & $ & $ & Hr)".
    by iApply (release_root (CacheBuilder.callbacks b) γ pool η other out t with "Hr").
  Qed.
End Agreement.
