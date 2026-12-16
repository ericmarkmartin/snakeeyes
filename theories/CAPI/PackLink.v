From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Indexed Construction SequenceStorage
  BuilderProfile TuplePack Packing.
From SnakeEyes.Iris Require Import Contract ArgumentList Ownership Methods TuplePack PackState Packing.
From SnakeEyes.CAPI Require Import Ssize Reference Binding TuplePack HandleTable.

Section Link.
  Context `{Countable Id, !Infinite Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (sequence_entry Id), !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty : Id.
  Variable tab : table Id.
  Local Notation model := (storage_packing (builder_effects policy) empty).
  Local Notation state := (packing_state policy γ η ρ empty).
  Local Notation hold := (root γ).
  Local Notation receive := (at_pointer tab hold).
  Local Notation read := (read_pointer tab).
  Local Notation give := (publish_pointer tab).
  Local Notation worker := (raw_pack policy γ η ρ empty index_value read give).

  (* One typed foreign import per arity. The count word and the handle
     list must agree before the graph worker will run. *)
  Definition packs arity (fn : loc) : iProp Σ :=
    (□ ∀ n args Φ, ⌜length args = arity⌝ -∗
      run worker (n,args) Φ -∗ WP pack_call fn (n,args) {{ Φ }})%I.

  Theorem packing_api arity fn :
    packs arity fn -∗ pack_api model state receive receive arity fn.
  Proof.
    iIntros "#Hbody".
    iPoseProof (implements_pack policy γ η ρ empty index_value (argument receive) read give
      pointer_value receive arity with "[] []") as "#H".
    - iApply read_spec.
    - iApply publish_spec.
    - iIntros "!>" (n args loans w Hcheck) "Hl Hw".
      iApply ("Hbody" $! n args.*1 _ with "[]").
      + iPureIntro. by rewrite length_fmap; apply Hcheck.
      + by iApply ("H" $! n args loans w with "[//] Hl Hw").
  Qed.

  (* An implementation proof can specialize the generic client rule
     to a precise next world, including the no-allocation branches. *)
  Theorem wp_prediction arity fn n args loans w :
    length args = arity -> index_value n (Z.of_nat arity) -> covers loans args ->
    let r := predict policy empty args.*2 w in
    packs arity fn -∗ borrowed_list (argument receive) loans -∗ state w None -∗
    WP pack_call fn (n,args.*1) {{ v,
      ⌜val_to_loc v = Some (outcome_pointer tab r.1)⌝ ∗
      borrowed_list (argument receive) loans ∗ success_refs hold r.1 ∗ state r.2 (pending r.1) }}.
  Proof.
    iIntros (<- Hn Hcover r) "#Hbody Hl Hw".
    iPoseProof (run_pack policy γ η ρ empty index_value (argument receive) read give
      pointer_value receive n args loans w Hn Hcover with "[] [] Hl Hw") as "H".
    - iApply read_spec.
    - iApply publish_spec.
    - iApply ("Hbody" $! n args.*1 _ with "[]"); first by rewrite length_fmap.
      iApply (run_wand worker with "H"). iIntros (v) "H".
      iDestruct "H" as (out) "[Href H]".
      iDestruct "H" as (after [_ [-> ->]]) "[Hl Hw]".
      iFrame "Hl Hw". unfold r. destruct (predict policy empty args.*2 w).1 as [x|e].
      + iDestruct "Href" as (p [Hp _]) "[-> Hx]". by iFrame.
      + iDestruct "Href" as %Hnull. done.
  Qed.
End Link.
