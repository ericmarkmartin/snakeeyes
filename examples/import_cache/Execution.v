From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram CacheProfile CacheObservation.
From SnakeEyes.Iris Require Import Ownership CountedTransition RegisteredCache CacheExecution.
From SnakeEyes.CAPI Require Import Unary Status Binding.
From SnakeEyes.Examples.ImportCache Require Import Rechecked.

Section Agreement.
  Context `{!refinedcG Σ, Countable Id} {S : Type}.
  Variable p : program S Id.
  Variable runtime : world S Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable exception_type : world S Id -> Id -> loc.
  Variable client get drop probe : loc.
  Local Notation services :=
    (status_services (profile p) runtime receiver owned exception_type client get drop probe).

  Theorem wp_observation ptr name s rs out after :
    observation p name s = (out,after) ->
    services -∗ receiver ptr name -∗ runtime (s,rs) None -∗
    WP call_ptr client ptr {{ v, receiver ptr name ∗
      int_result runtime bool_code out (after,rs) v }}.
  Proof.
    iIntros (Hanswer) "Hservices Hp Hw".
    iPoseProof (wp_trace (profile p) runtime receiver owned exception_type
      client get drop probe ptr name (s,rs) with "Hservices Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r final Htrace) "Hw".
    apply observation_exact in Htrace. rewrite Hanswer in Htrace.
    by destruct Htrace as [-> ->].
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.

  (* Compare two runs with the same callback state. They carry separate
     ownership and can have different surrounding root multisets. The C
     service contract and the graph realization are independent premises. *)
  Theorem wp_agreement ptr name s rs gs out after :
    supported p pool -> observation p name s = (out,after) ->
    services -∗ receiver ptr name -∗ runtime (s,rs) None -∗
    root γ name -∗ counted γ pool η s gs None -∗
    WP call_ptr client ptr {{ v, receiver ptr name ∗
      runtime (after,rs) (pending out) ∗
      ∃ z, ⌜val_to_Z v i32 = Some z⌝ ∗ finished pool γ η name gs out after z }}.
  Proof.
    iIntros (Hok Hanswer) "Hsvc Hp Hw Hname Hg".
    iMod (execute p pool γ η name s gs out after Hok Hanswer with "Hname Hg") as (z) "Hdone".
    iPoseProof (wp_observation ptr name s rs out after Hanswer with "Hsvc Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iEval (rewrite int_result_equiv) in "H". iDestruct "H" as "[%Hz $]".
    iDestruct "Hdone" as "[-> Hrest]". iExists (code out). by iFrame.
  Qed.
End Agreement.
