From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace VectorCall StackScene
  StackTrace RepeatCall StackRepeated.
From SnakeEyes.Iris Require Import Ownership Methods StackState StackTrace StackRepeated.
From SnakeEyes.CAPI Require Import Binary Reference ArgumentLink HandleTable HandleDrop RepeatCall
  CheckedHandle CheckedArguments.
From SnakeEyes.Examples.VariadicCalls Require Import Code Concrete.

Section Client.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Existing Instance objects_rootsG.
  Variable γ : object_names.
  Variable η χ : gname.
  Variable tab : table nat.
  Variable client fn api drop : loc.
  Local Notation runtime := (StackState.state γ η χ).
  Local Notation hold := (root γ).
  Local Notation keep := ((hold 6%nat ∗ hold 9%nat)%I).
  Local Notation checked := (testable γ tab).
  Local Notation owns := (at_pointer tab checked).
  Local Notation raw_links input := (links input (publish_pointer tab)
    MethodEntry (worker γ η) 7 api).
  Local Notation body := (raw_links (checked_read tab)).
  Local Notation self := (address tab 6%nat).
  Local Notation key := (address tab 9%nat).
  Local Notation valid := (λ _ : scene, True).

  (* Only the receiver can be returned here, even after rebinding.
     Consequently the C branch needs one pointer validity fact. *)
  Lemma method_service_checked :
    fntbl_entry fn (impl_client_method_five api) -∗ body -∗ wp_if_precond self -∗
    pair_service runtime owns keep valid StackRepeated.step fn self key.
  Proof.
    have Hperm : Persistent (wp_if_precond self).
    { unfold wp_if_precond. destruct self.1; apply _. }
    iIntros "#Hfn #Hbody #Htest !>" (w _) "[Hx Hn] Hw".
    iPoseProof (wp_scene_checked γ η χ tab fn api w with "Hfn Hbody Hx Hn Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hx & Hn & Href & Hw)".
    iFrame "Hx Hn".
    have Hstep : StackRepeated.step w (method_run w).1 (method_run w).2 by apply method_exact.
    iExists (method_run w).1,(method_run w).2. iSplit; first done.
    rewrite returned_pointer. iFrame "Hw". iSplit; first done.
    destruct (method_run w) as [[x|e] after]; last done.
    have -> := same_receiver w x after Hstep. iFrame "Href Htest".
  Qed.

  Theorem wp_repeated_checked m :
    fntbl_entry client (impl_client_method_repeated drop fn) -∗
    fntbl_entry fn (impl_client_method_five api) -∗
    body -∗ drops γ tab drop -∗ wp_if_precond self -∗
    keep -∗ runtime (start m) None -∗
    WP call_pair client self key {{ v,
      ⌜val_to_loc v = Some (outcome_pointer tab (returned m))⌝ ∗ keep ∗
      success_refs hold (returned m) ∗ runtime (final m) (pending (returned m)) }}.
  Proof.
    iIntros "Hclient Hfn Hbody Hdrop Htest Hkeep Hw".
    have Hready : ready_again StackRepeated.step valid (start m) by split; done.
    iPoseProof (wp_repeat_pair runtime owns keep valid StackRepeated.step no_change client fn drop
      self key (start m) Hready
      with "Hclient [Hfn Hbody Htest] [Hdrop] [] Hkeep Hw") as "H".
    - by iApply (method_service_checked with "Hfn Hbody Htest").
    - by iApply (release_testable γ tab pool (extra γ η χ) with "Hdrop").
    - iApply testable_pointer.
    - iApply (wp_wand with "H"). iIntros (v) "[Hkeep H]".
      iDestruct "H" as (out w Hstep) "H".
      destruct (proj1 (repeated m out w) Hstep) as [-> ->].
      iEval (rewrite returned_pointer) in "H".
      iDestruct "H" as "($ & Href & Hw)". iFrame "Hkeep Hw".
      destruct (returned m) as [x|e]; last done.
      iDestruct "Href" as "[$ _]".
  Qed.

  Lemma method_service :
    fntbl_entry fn (impl_client_method_five api) -∗ raw_links (read_pointer tab) -∗ wp_if_precond self -∗
    pair_service runtime owns keep valid StackRepeated.step fn self key.
  Proof.
    iIntros "Hfn Hlink Htest".
    iApply (method_service_checked with "Hfn [Hlink] Htest").
    by iApply (restrict_arguments with "Hlink").
  Qed.

  Theorem wp_repeated m :
    fntbl_entry client (impl_client_method_repeated drop fn) -∗
    fntbl_entry fn (impl_client_method_five api) -∗
    raw_links (read_pointer tab) -∗ drops γ tab drop -∗ wp_if_precond self -∗
    keep -∗ runtime (start m) None -∗
    WP call_pair client self key {{ v,
      ⌜val_to_loc v = Some (outcome_pointer tab (returned m))⌝ ∗ keep ∗
      success_refs hold (returned m) ∗ runtime (final m) (pending (returned m)) }}.
  Proof.
    iIntros "Hclient Hfn Hlink Hdrop Htest Hkeep Hw".
    iApply (wp_repeated_checked m with "Hclient Hfn [Hlink] Hdrop Htest Hkeep Hw").
    by iApply (restrict_arguments with "Hlink").
  Qed.
End Client.
