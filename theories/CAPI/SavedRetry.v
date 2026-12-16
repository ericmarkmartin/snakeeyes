From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects SavedRetry.
From SnakeEyes.Iris Require Import Contract SavedRetry.
From SnakeEyes.CAPI Require Import Exception Reference Binding CheckedPointer.

Section Save.
  Context `{!refinedcG Σ}.

  Definition saved_cell (dst : loc) (written : option val) :=
    (⌜has_layout_loc dst void*⌝ ∗ dst ↦ default (val_of_loc NULL_loc) written)%I.

  Definition retry_calls call (get : loc) (Φ : option val -> val -> iProp Σ) v :=
    on_pointer
      (WP Call (Val get) [] {{ u,
        ⌜∃ p, pointer_value u (Some p)⌝ ∗ WP call {{ Φ (Some u) }} }})%I
      (λ p, Φ None (val_of_loc p)) v.

  Lemma retry_calls_wand call get (Φ Ψ : option val -> val -> iProp Σ) v :
    retry_calls call get Φ v -∗
    (∀ written result, Φ written result -∗ Ψ written result) -∗
    retry_calls call get Ψ v.
  Proof.
    iIntros "[[Hv Hget]|Hok] Hk".
    - iLeft. iFrame "Hv". iApply (wp_wand with "Hget").
      iIntros (u) "[$ Hretry]". iApply (wp_wand with "Hretry"). by iApply "Hk".
    - iDestruct "Hok" as (p) "(Hp & Htest & H)".
      iRight. iExists p. iFrame "Hp Htest". by iApply "Hk".
  Qed.

  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owns : loc -> O -> iProp Σ.
  Variable error : loc -> E -> iProp Σ.
  Variable input : iProp Σ.
  Variable success : O -> iProp Σ.
  Variable attempt : effect W O E.
  Local Notation result := (attempt_post runtime pointer_value owns input success attempt).
  Local Notation final := (saved_post runtime pointer_value owns input success attempt).

  Definition retry_reply w (written : option val) v : iProp Σ :=
    match written with
    | None => final w None v
    | Some u => (∃ first, exception_reference error (Some first) u ∗
        final w (Some first) v)%I
    end.

  Definition saved_output w dst v :=
    (∃ written, saved_cell dst written ∗ retry_reply w written v)%I.

  (* The caller keeps the initial null word if the first call succeeds,
     or a new reference when a retry was needed. *)
  Definition stored_exception dst (saved : option E) : iProp Σ :=
    match saved with
    | None => saved_cell dst None
    | Some first => (∃ u, saved_cell dst (Some u) ∗ exception_reference error (Some first) u)%I
    end.

  Lemma saved_output_split w dst v :
    saved_output w dst v -∗ ∃ saved, stored_exception dst saved ∗ final w saved v.
  Proof.
    iDestruct 1 as ([u|]) "[Hdst H]".
    - iDestruct "H" as (first) "[Href H]". iExists (Some first). iFrame "H".
      iExists u. by iFrame.
    - iExists None. by iFrame.
  Qed.

  Lemma saved_output_failed w dst v :
    val_to_loc v = Some NULL_loc ->
    saved_output w dst v -∗
    ∃ first mid last after,
      ⌜attempt w (Raised first) mid ∧ attempt mid (Raised last) after⌝ ∗
      stored_exception dst (Some first) ∗ runtime after (Some last) ∗ input.
  Proof.
    iIntros (Hv) "H".
    iDestruct (saved_output_split with "H") as (saved) "[Herr H]".
    iDestruct (saved_post_failed with "H") as (first mid last after [-> Htrace]) "[Hw Hin]".
    { intros p [Hp Hnz]. rewrite Hv in Hp. by injection Hp as <-. }
    iExists first, mid, last, after. by iFrame.
  Qed.

  Lemma saved_output_succeeded w dst v :
    val_to_loc v ≠ Some NULL_loc ->
    saved_output w dst v -∗
    ∃ saved x after, ⌜saved_retry attempt w saved (Returned x) after⌝ ∗
      stored_exception dst saved ∗ optional_ref owns (Some x) v ∗ runtime after None ∗ success x.
  Proof.
    iIntros (Hv) "H".
    iDestruct (saved_output_split with "H") as (saved) "[Herr H]".
    iDestruct (saved_post_succeeded with "H") as (x after Htrace) "(Hown & Hw & Hex)";
      first exact Hv.
    iExists saved, x, after. iFrame "Herr Hw Hex". by iSplit.
  Qed.

  (* The first result is loaded from a stack local on success. Only
     nonzero results take this path, so the load preserves its value. *)
  Lemma wp_retry_calls call get w :
    WP call {{ result w }} -∗
    (∀ first mid, ⌜attempt w (Raised first) mid⌝ -∗ input -∗ runtime mid None -∗
      WP call {{ result mid }}) -∗
    get_raised_spec runtime error get -∗ success_test wp_if_precond owns success -∗
    WP call {{ retry_calls call get (retry_reply w) }}.
  Proof.
    iIntros "Hcall Hnext Hget Htest".
    iEval (rewrite get_raised_spec_equiv) in "Hget".
    iPoseProof (run_saved_retry runtime pointer_value wp_if_precond owns error
      input success attempt (projected_binding (λ _ : unit, call) id)
      (projected_binding (λ _ : unit, Call (Val get) []) id) w
      with "Hcall Hnext Hget Htest") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[Hfail|Hok]".
    - iLeft. done.
    - iDestruct "Hok" as (p [Hv Hnz]) "[Htest H]".
      iRight. iExists p. iSplit; first done. iFrame "Htest".
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; done.
  Qed.
End Save.
