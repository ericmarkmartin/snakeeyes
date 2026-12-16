From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects VectorCall StackScene StackTrace.
From SnakeEyes.Iris Require Import Ownership Methods StackState StackScene StackTrace
  AreaLedger StackBuffer.
From SnakeEyes.CAPI Require Import Binary Binding Reference BuildValue ArgumentLink HandleTable
  CheckedHandle CheckedArguments.
From SnakeEyes.Examples.VariadicCalls Require Import Code Link.

Section Client.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Existing Instance objects_rootsG.
  Variable γ : object_names.
  Variable η χ : gname.
  Variable tab : table nat.
  Variable client api : loc.
  Local Notation runtime := (StackState.state γ η χ).
  Local Notation hold := (root γ).
  Local Notation receive := (at_pointer tab hold).
  Local Notation self := (address tab 6%nat).
  Local Notation key := (address tab 9%nat).

  (* The same linked service works before and after the class change.
     A proof of the foreign body remains explicit. There is no separate
     assumption that the C entry satisfies its API specification. *)
  Theorem wp_scene_checked w :
    let r := method_run w in
    fntbl_entry client (impl_client_method_five api) -∗
    links (checked_read tab) (publish_pointer tab) MethodEntry (worker γ η) 7 api -∗
    hold 6%nat -∗ hold 9%nat -∗ runtime w None -∗
    WP call_pair client self key {{ out,
      ⌜val_to_loc out = Some (outcome_pointer tab r.1)⌝ ∗
      hold 6%nat ∗ hold 9%nat ∗ success_refs hold r.1 ∗ runtime r.2 (pending r.1) }}.
  Proof.
    iIntros (r) "Hfn Hbody Hx Hn Hw".
    iPoseProof (wp_forwarded γ model memory (extra γ η χ) receive receive
      (checked_read tab) (publish_pointer tab) (lease χ) (allocator γ η)
      (StackScene.call γ η) (StackScene.lookup γ η) (StackScene.release γ η) client api self key 6%nat 9%nat
      w r.1 r.2 eq_refl (method_exact w)
      with "Hfn [] [] [] [] [] [] [] Hbody [Hx] [Hn] Hw") as "H".
    - iApply checked_spec.
    - iApply lookup_spec.
    - iApply acquire_area.
    - iApply release_area.
    - iApply StackScene.call_spec.
    - iApply release_spec.
    - iApply publish_spec.
    - by rewrite live_pointer.
    - by rewrite live_pointer.
    - iApply (wp_wand with "H"). iIntros (v) "H".
      rewrite !live_pointer returned_pointer. iDestruct "H" as "($ & $ & $)".
  Qed.

  Theorem wp_scene w :
    let r := method_run w in
    fntbl_entry client (impl_client_method_five api) -∗
    links (read_pointer tab) (publish_pointer tab) MethodEntry (worker γ η) 7 api -∗
    hold 6%nat -∗ hold 9%nat -∗ runtime w None -∗
    WP call_pair client self key {{ out,
      ⌜val_to_loc out = Some (outcome_pointer tab r.1)⌝ ∗
      hold 6%nat ∗ hold 9%nat ∗ success_refs hold r.1 ∗ runtime r.2 (pending r.1) }}.
  Proof.
    iIntros (r) "Hfn Hlink Hx Hn Hw".
    iApply (wp_scene_checked w with "Hfn [Hlink] Hx Hn Hw").
    by iApply (restrict_arguments with "Hlink").
  Qed.
End Client.
