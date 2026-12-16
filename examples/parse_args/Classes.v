From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing ParseArgs Lookup ArgumentSlots
  GraphArguments ArgumentExample RequiredSample NullOutput.
From SnakeEyes.Iris Require Import Ownership Collection GraphArguments NullSample StatusSample.
From SnakeEyes.CAPI Require Import CString AsciiConversion ParseArgs ArgumentSlots
  HandleTable HandleDrop RootPointer PositionLink NullOutput CountedProbe GraphStatus.
From SnakeEyes.Examples.ParseArgs Require Import Code Classify.

Section Classes.
  Context `{!objectsG Σ nat, !ghost_varG Σ (option nat), !refinedcG Σ}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 2%nat).
  Local Notation heap := RequiredSample.input.
  Local Notation first := StatusSample.selected.
  Local Notation initial := [val_of_loc NULL_loc;val_of_loc (ptr value)].

  (* One of three service combinations suffices. A supplied result
     skips the probe. A failed parse skips the promotion. Only an
     accepted omission reaches both calls. *)
  Definition status_services pin probe k (allow : bool) :=
    match k with
    | Original ArgumentExample.Empty =>
        ((if allow then promotes γ tab pin else emp) ∗ probes γ ρ tab probe)%I
    | Original Other => probes γ ρ tab probe
    | _ => promotes γ tab pin
    end.

  Lemma status_services_exact pin probe k allow :
    status_services pin probe k allow ⊣⊢
    when_success γ tab pin (first k allow) ∗ probe_when γ ρ tab probe (first k allow).
  Proof.
    destruct k as [[| | |]|[|]],allow; try done;
      rewrite /probe_when /when_success /first /= /Iris.Methods.success_refs;
      by rewrite ?left_id ?right_id.
  Qed.

  Theorem wp_status_fixture client keep pair api pin release probe f bytes d e k allow :
    matches (empty_pattern allow) bytes ->
    fntbl_entry client (impl_client_first_status probe release keep) -∗
    fntbl_entry keep (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    status_services pin probe k allow -∗ drops γ tab release -∗
    root γ target -∗ name f bytes -∗ cells [d;e] initial -∗
    counted γ ρ system typ (heap k) initial_roots None -∗ group_facts γ (records (heap k)) -∗
    WP Call (Val client) [Val (ptr target); Val f.1; Val d; Val e] {{ v,
      ⌜val_to_Z v i32 = Some (optional_status (first k allow))⌝ ∗ name f bytes ∗
      cells [d;e] (patch (ArgumentSlots.encode ptr) initial (edited k)) ∗ finished γ ρ k allow }}.
  Proof.
    iIntros (Hm) "Hfn Hkeep Hpair Hapi Hsvc Hdrop Ht Hf Hd Hw Hfacts".
    iEval (rewrite status_services_exact -result_exact) in "Hsvc".
    iDestruct "Hsvc" as "[Hpin Hprobe]".
    iPoseProof (wp_first_status γ ρ system typ tab client keep pair api pin release probe
      (empty_pattern allow) f bytes target (heap k) reserved d e (val_of_loc NULL_loc)
      (val_of_loc (ptr value)) (empty_valid _ _ Hm) (empty_arity allow)
      (λ _, val_to_of_loc _) with "Hfn Hkeep Hpair Hapi Hpin Hdrop Hprobe Ht Hf Hd Hw") as "H".
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v) "H".
    iEval (rewrite result_exact edits_exact) in "H".
    iDestruct "H" as "(Hv & Hf & Hd & Hw)".
    iMod (finish γ ρ k allow with "Hw Hfacts") as "Hgraph".
    iModIntro. by iFrame.
  Qed.
End Classes.
