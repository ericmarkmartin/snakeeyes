From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing ParseArgs
  ArgumentSlots GraphArguments ArgumentExample RequiredObject RequiredSample.
From SnakeEyes.Iris Require Import Contract Ownership Methods Collection Tracing
  CountedGraph CountedSweep GraphArguments RequiredObject RequiredSample.
From SnakeEyes.CAPI Require Import Binding CString AsciiConversion ParseArgs
  ArgumentSlots HandleTable HandleDrop RootPointer PositionLink PositionReport
  PositionCount RequiredObject.
From SnakeEyes.Examples.ParseArgs Require Import Code KeepFirst.
Require SnakeEyes.Examples.ParseArgs.RetiredOutputs.

Definition cell_images (tab : table nat) k both a b :=
  let first := val_of_loc (address tab value) in
  match k with
  | Original s => RetiredOutputs.representations first s both a b
  | Distinct _ => [first; val_of_loc (address tab second)]
  end.

Lemma cell_images_exact tab k both a b :
  patch (ArgumentSlots.encode (address tab)) [a;b]
    (writes (Runtime.RequiredSample.observed k both)) = cell_images tab k both a b.
Proof. destruct k as [s|b']; [apply RetiredOutputs.records_words|done]. Qed.

Section Clients.
  Context `{!objectsG Σ nat, !ghost_varG Σ (option nat), !refinedcG Σ}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 2%nat).
  Local Notation picked := Runtime.RequiredSample.answer.
  Local Notation source := Runtime.RequiredSample.input.

  (* In both distinct-item examples the same two pointer words are
     stored. Only the graph edge determines the second item's fate. *)
  Theorem wp_saved_outputs k both client pair api pin release f bytes d e a b :
    matches (pattern_for both) bytes ->
    let result := picked k both in
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    pin_when γ tab pin result -∗ drops γ tab release -∗
    name f bytes -∗ cells [d;e] [a;b] -∗ fixture_state γ ρ k -∗
    WP Call (Val client) [Val (ptr target); Val f.1; Val d; Val e] {{ v,
      ⌜val_to_loc v = Some (outcome_pointer tab result)⌝ ∗ name f bytes ∗
      cells [d;e] (cell_images tab k both a b) ∗ success_refs (testable γ tab) result ∗
      saved_graph γ ρ k both ∗ lifetime γ k both }}.
  Proof.
    iIntros (Hm result) "Hfn Hpair Hapi Hpin Hdrop Hf Hd (Hw & Ht & Hfacts)".
    have Hp := pattern_valid target both bytes Hm.
    unfold result. rewrite -selection_exact.
    iPoseProof (wp_keep_sweep γ ρ system typ tab client pair api pin release (pattern_for both)
      f bytes target (source k) reserved d e a b Hp (pattern_size both) (pattern_minimum both)
      with "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw Hfacts") as "H".
    iApply (wp_wand with "H").
    iIntros (v) "(Hf & (_ & Hv & Hd & Hx & Hw) & Hfacts & Hdead)".
    rewrite selection_exact report_exact cell_images_exact (counted_roots k both).
    iFrame "Hv Hf Hd Hx Hw Hfacts". by iApply (lifetime_exact with "Hdead").
  Qed.
End Clients.
