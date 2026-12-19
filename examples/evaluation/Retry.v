From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects EvalScene CacheProgram EvaluationErrors
  ExtendedStages ExtendedScene CheckedTrace.
From SnakeEyes.Iris Require Import Ownership RootList RegisteredReply RegisteredResult
  ExtendedShared ExtendedPool RetryExample.
From SnakeEyes.CAPI Require Import HandleTable Evaluation ExtendedFraction ExtendedReporter
  PointerWrite RegisteredTake CountedReply RetryPlan RetryCapture.
From SnakeEyes.Examples.Evaluation Require Import Code Proof.
Require SnakeEyes.Examples.Evaluation.Prefix.
From SnakeEyes.Runtime Require Import RetryScene.

Definition allowed (_ : world scene nat) (x : request nat) :=
  x = ExtendedScene.input Aliases ∨ x = ExtendedScene.input Duplicate.
Definition accepted k := k = Aliases ∨ k = Duplicate.

Lemma first_allowed t : accepted (before t).
Proof. destruct t; by [left|right]. Qed.

Lemma first_hit t x : outcome (phase t) = Returned x -> t = Immediate ∧ x = value.
Proof. destruct t; try discriminate. by intros [= <-]. Qed.

Definition replacement t :=
  match t with Immediate => left_key | _ => right_key end.

Lemma replacement_after t e : saved t = Some e -> replacement t = right_key.
Proof. destruct t; try discriminate; done. Qed.

Section Keywords.
  Context `{!refinedcG Σ}.
  Variable tab : table nat.
  Variable values keys : loc.
  Local Notation ptr := (address tab).
  Definition args := retry_arguments (ptr code_id) (ptr global_id) values keys
    (ptr kw_defaults) (ptr cells).
  Definition storage k := Prefix.storage tab args k 1 1.

  (* The replacement writes through the same pointer used by the
     previous call. Each attempt restores full access to the array. *)
  Lemma install k (P : iProp Σ) :
    accepted k -> storage k -∗ (storage Aliases -∗ P) -∗
    writes (keys offset{void*}ₗ 2) (val_of_loc (ptr right_key)) P.
  Proof.
    iIntros (Hk) "(%Hpos & Hv & Hkws) Hnext".
    destruct Hk as [-> | ->].
    - iApply (write_array keys _ 2 (ptr right_key) (ptr right_key) P with "Hkws"); first done.
      iIntros "Hkws". iApply "Hnext". iSplit; first done. iSplitL "Hv"; done.
    - iApply (write_array keys _ 2 (ptr left_key) (ptr right_key) P with "Hkws"); first done.
      iIntros "Hkws". iApply "Hnext". iSplit; first done. iSplitL "Hv"; done.
  Qed.
End Keywords.

Section Client.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Variable client checked take api probe report : loc.
  Variable values keys dest : loc.
  Local Notation ptr := (address tab).
  Local Notation pool := diagnostic_pool.
  Local Notation loans := (shared Aliases).
  Local Notation roots := (initial_roots Aliases).
  Local Notation held := (list_roots γ loans).
  Local Notation runtime := (registered γ pool η).
  Local Notation vector := (args tab values keys).
  Local Notation cells_at k := (storage tab values keys k).
  Local Notation fn := (impl_client_checked_extended report probe api).

  Definition service t := entries ExtendedScene.services pool γ η tab loans
    allowed (announce t) fn checked api probe report.

  Theorem wp_attempt sample k s rs r t :
    accepted k -> invoke sample k s = (r,t) ->
    service sample -∗ cells_at k -∗ held -∗ runtime (s,rs) None -∗
    WP call_extended checked vector {{ v,cells_at k ∗ held ∗ tested tab r v ∗
      returned γ pool η rs r t }}.
  Proof.
    iIntros (Hk Hrun) "Hservice Hstorage Hloans Hw".
    have Hok : allowed (s,rs) (ExtendedScene.input k) by destruct Hk as [-> | ->]; [left|right].
    iEval (rewrite /storage Prefix.split_storage) in "Hstorage".
    iDestruct "Hstorage" as "(Ha & %Hsame & Htail)".
    iPoseProof (ExtendedReporter.wp_program ExtendedScene.services pool γ η tab loans
      allowed (announce sample) (Shares (1/2) 1 (1/2)) fn checked api probe report vector
      (ExtendedScene.input k) s rs r t safe reporter (checked_shape api probe report)
      Hok (covered k) Hrun with "Hservice Ha Hloans Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Ha $]".
    rewrite /storage Prefix.split_storage. by iFrame.
  Qed.

  Local Notation word := (slot tab dest).
  Definition inputs t := retry_values (ptr code_id) (ptr global_id) values keys
      (ptr kw_defaults) (ptr cells) (ptr (replacement t)) dest.
  Definition run t := Call (Val client) (Val <$> inputs t).
  Definition frame := (cells_at Aliases ∗ held)%I.
  Definition after t old :=
    reply γ pool η tab dest old roots (saved t) (answer t) (finish t) frame.

  Theorem wp_retry t old :
    fntbl_entry client (impl_client_retry_keywords take checked) -∗
    service t -∗ transfers (S:=scene) γ pool η tab take -∗
    word old None -∗ cells_at (before t) -∗ held -∗ runtime (start t,roots) None -∗
    WP run t {{ after t old }}.
  Proof.
    iIntros "Hfn #Hservice Htake Hslot Ha Hloans Hw".
    iApply (wp_retry_dispatch client checked take (ptr code_id) (ptr global_id)
      values keys (ptr kw_defaults) (ptr cells) (ptr (replacement t)) dest
      (after t old) with "Hfn").
    iPoseProof (wp_attempt t (before t) (start t) roots (outcome (phase t)) (between t)
      (first_allowed t) (RetryScene.first t) with "Hservice Ha Hloans Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Ha & Hloans & Htest & Hr)".
    destruct (outcome (phase t)) as [x|e] eqn:Hfirst.
    - destruct (first_hit _ _ Hfirst) as [-> ->].
      iApply (RetryCapture.hit γ pool η tab dest old retry_plan checked take keys
        (ptr left_key) (inputs Immediate) roots value (between Immediate) frame v
        with "Hslot [Ha Hloans] Htest Hr"). by iFrame.
    - have He : saved t = Some e by rewrite /saved Hfirst.
      have Hkey := replacement_after t e He.
      rewrite /after He Hkey.
      iApply (RetryCapture.retry γ pool η tab dest old retry_plan checked take keys
        (ptr right_key) _ roots e (between t) (answer t) (finish t) frame v
        with "Htake Hslot Htest Hr [Ha Hloans]").
      iIntros "Hw". iApply (install tab values keys (before t) _ (first_allowed t) with "Ha").
      iIntros "Ha". iPoseProof (wp_attempt t Aliases (between t) (register roots (Some e))
        (answer t) (finish t) (or_introl eq_refl) (RetryScene.second t e He)
        with "Hservice Ha Hloans Hw") as "H".
      iApply (wp_wand with "H"). iIntros (r) "($ & $ & $)".
  Qed.

  (* When the first attempt returns its positional argument, the
     argument root and the returned root are independent. The old
     contents of the output slot survive byte for byte. *)
  Corollary wp_immediate old :
    fntbl_entry client (impl_client_retry_keywords take checked) -∗
    service Immediate -∗ transfers (S:=scene) γ pool η tab take -∗
    word old None -∗ cells_at Aliases -∗ held -∗ runtime (start Immediate,roots) None -∗
    WP run Immediate {{ v,word old None ∗ frame ∗ tested tab (Returned value) v ∗
      root γ value ∗ runtime (finish Immediate,ordinary Immediate) None ∗
      ⌜multiplicity value roots = 1%nat ∧ multiplicity value (all_roots Immediate) = 2%nat⌝ }}.
  Proof.
    iIntros "Hfn Hservice Htake Hslot Ha Hloans Hw".
    iPoseProof (wp_retry Immediate old with "Hfn Hservice Htake Hslot Ha Hloans Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & _ & $ & $)".
    iPureIntro. by vm_compute.
  Qed.

  (* Saving one occurrence does not clear a later exception. This
     postcondition names both holders of the same exception. *)
  Corollary wp_twice old :
    fntbl_entry client (impl_client_retry_keywords take checked) -∗
    service RaisesTwice -∗ transfers (S:=scene) γ pool η tab take -∗
    word old None -∗ cells_at Aliases -∗ held -∗ runtime (start RaisesTwice,roots) None -∗
    WP run RaisesTwice {{ v,word old (Some body_error) ∗ frame ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ root γ body_error ∗
      runtime (finish RaisesTwice,ordinary RaisesTwice) (Some body_error) ∗
      ⌜multiplicity body_error (ordinary RaisesTwice) = 1%nat ∧
        multiplicity body_error (all_roots RaisesTwice) = 2%nat⌝ }}.
  Proof.
    iIntros "Hfn Hservice Htake Hslot Ha Hloans Hw".
    iPoseProof (wp_retry RaisesTwice old with "Hfn Hservice Htake Hslot Ha Hloans Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & [$ _] & $ & _ & $)".
    iPureIntro. destruct same_error_counts as [_ [H1 [H2 _]]]. done.
  Qed.

  (* The first reserve fails, both allocated tuples are released,
     and the reporter returns with storage available for the retry.
     The caller now owns both the error and the aliased result. *)
  Corollary wp_recovery old :
    fntbl_entry client (impl_client_retry_keywords take checked) -∗
    service RecoversVector -∗ transfers (S:=scene) γ pool η tab take -∗
    word old None -∗ cells_at Duplicate -∗ held -∗ runtime (start RecoversVector,roots) None -∗
    WP run RecoversVector {{ v,word old (Some memory_error) ∗ frame ∗
      tested tab (Returned value) v ∗ root γ memory_error ∗ root γ value ∗
      runtime (finish RecoversVector,ordinary RecoversVector) None ∗
      ⌜multiplicity memory_error (all_roots RecoversVector) = 1%nat ∧
        multiplicity value (all_roots RecoversVector) = 2%nat⌝ }}.
  Proof.
    iIntros "Hfn Hservice Htake Hslot Ha Hloans Hw".
    iPoseProof (wp_retry RecoversVector old with "Hfn Hservice Htake Hslot Ha Hloans Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $ & $ & $)".
    iPureIntro. by vm_compute.
  Qed.

  (* A continuation outside the generated code consumes both caller
     references, including the saved one. It leaves the pending
     occurrence in the interpreter and returns writable output bytes. *)
  Theorem wp_close t old :
    fntbl_entry client (impl_client_retry_keywords take checked) -∗
    service t -∗ transfers (S:=scene) γ pool η tab take -∗
    word old None -∗ cells_at (before t) -∗ held -∗ runtime (start t,roots) None -∗
    WP run t {{ _, |==> ⌜has_layout_loc dest void*⌝ ∗ dest ↦|void*| ∗ frame ∗
      runtime (closed_state t,roots) (pending (answer t)) }}.
  Proof.
    iIntros "Hfn Hservice Htake Hslot Ha Hloans Hw".
    iPoseProof (wp_retry t old with "Hfn Hservice Htake Hslot Ha Hloans Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    by iApply (RetryCapture.close γ pool η tab dest old ExtendedScene.drop with "H").
  Qed.
End Client.
