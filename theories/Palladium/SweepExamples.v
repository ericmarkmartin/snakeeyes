From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Objects Indexed SequenceStorage Tracing.
From SnakeEyes.Iris Require Import Ownership RootList Collection SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Retention FrameSweep Examples Counterexamples.

Definition before_inspect := Running [4;3] (Call InspectRecord 0 (ReturnConstant 0)).
Definition after_clear := clear_payload (initial_state ListPayload) 3 receiver_header.
Definition kept_roots : gmultiset nat := list_to_set_disj [4;3;5].
Definition omitted_roots : gmultiset nat := list_to_set_disj [3;5].
Definition kept := collect_state after_clear kept_roots.
Definition omitted := collect_state after_clear omitted_roots.

(* A reachable collection point. No callback remains in flight and
   the list has lost both edges to 4. The runtime reserves root 5. *)
Lemma reach_cleared_frame :
  rtc (erased_step (Λ := palladium example_model))
    ([Running [3] (read_clear_use 0 (ReturnConstant 0))],(initial_state ListPayload,None))
    ([before_inspect],(after_clear,None)).
Proof.
  eapply rtc_l.
  { apply single_step.
    eapply BindItemStep with (x := 3) (r := Returned 4) (after := initial_state ListPayload).
    - done.
    - by exists receiver_header, ListPayload, receiver_items. }
  apply rtc_once, single_step.
  apply (CallStep example_model [4;3] ClearList 1 3 (Call InspectRecord 0 (ReturnConstant 0))
    (initial_state ListPayload) (Returned tt) after_clear); first done.
  by exists receiver_header, receiver_items.
Qed.

Example payloads_protected :
  protected_payloads (storage after_clear) [4;3].
Proof.
  intros x entry Hentry.
  rewrite /after_clear /clear_payload /initial_state /Initialization.sequence_start /= in Hentry.
  rewrite insert_insert_eq lookup_insert_Some lookup_empty in Hentry.
  destruct Hentry as [[-> _]|[_ Hbad]]; last discriminate.
  by right; left.
Qed.

Example sweep_preserves_loaded_item :
  object_at (objects kept) 4 (ObjectRecord 0 Ordinary ∅ []) ∧
  objects kept !! 6 = Some None ∧
  objects omitted !! 4 = Some None.
Proof. vm_compute. by repeat split. Qed.

Example sweep_candidate_set :
  candidates (sequence_heap (storage after_clear)) kept_roots = {[6 := ObjectRecord 0 Ordinary ∅ []]}.
Proof. vm_compute. reflexivity. Qed.

Section Frame.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.

  (* The collector needs only the record permission for 6. The list
     and item permissions may stay with the suspended interpreter. *)
  Lemma collect_cleared_frame γ η :
    sequence_store γ η (storage after_clear) kept_roots -∗
    list_roots γ [4;3] -∗ root γ 5 -∗ object_fact γ 6 1 (ObjectRecord 0 Ordinary ∅ []) ==∗
    sequence_store γ η (storage kept) kept_roots ∗
    list_roots γ [4;3] ∗ root γ 5 ∗ retired γ 6 ∗ ⌜live (objects kept) 4⌝.
  Proof.
    iIntros "Hs Hlocals $ Hdead".
    iMod (sweep_frame γ η (storage after_clear) kept_roots [4;3] payloads_protected
      with "Hs Hlocals [Hdead]") as "(Hs & Hlocals & Hretired & %Hlive)".
    { by rewrite sweep_candidate_set /group_facts big_sepM_singleton. }
    iModIntro. iFrame "Hs Hlocals". iSplit.
    - iEval (rewrite sweep_candidate_set /retired_facts big_sepM_singleton) in "Hretired".
      done.
    - iPureIntro. by apply Forall_cons in Hlive as [Hy _].
  Qed.
End Frame.

(* The boundary is explicit. The first trace ends at after_clear and
   the continuation starts in the world produced by the sweep. *)
Example complete_after_sweep :
  rtc (erased_step (Λ := palladium example_model))
    ([before_inspect],(kept,None))
    ([Finished (Returned 0%Z)],(kept,None)).
Proof.
  eapply rtc_l.
  { apply single_step. eapply CallStep with (x := 4) (r := Returned tt) (after := kept); first done.
    split; last done. exists (ObjectRecord 0 Ordinary ∅ []). exact (proj1 sweep_preserves_loaded_item). }
  apply rtc_once, single_step, ConstantStep.
Qed.

Example omitting_local_is_stuck :
  stuck (Λ := palladium example_model) before_inspect (omitted,None).
Proof.
  split; first done. intros obs q τ forks (_ & _ & Hstep).
  inversion Hstep as [|zs xs f i x body w r after Hx Hinspect| | | | | | | | |]; subst.
  simpl in Hx. injection Hx as <-. destruct Hinspect as [[d Hd] _].
  rewrite /object_at (proj2 (proj2 sweep_preserves_loaded_item)) in Hd. discriminate.
Qed.
