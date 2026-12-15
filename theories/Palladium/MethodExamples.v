From Stdlib Require Import String ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Objects CheckGraph Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Initialization Safety Examples Named NamedRuns Correspondence ObservedLength SlotProgram
  MethodEffect MethodAppend MethodSwap Append Lowering.

Definition before_method := install_slot (initial_state ListPayload) 3 (Override 7).
Definition after_method := append_self before_method 3 receiver_header receiver_items.

Section Example.
  Variable limit answer : Z.
  Local Notation primitive := (sequence_model limit 5).
  Local Notation table := (replace_override 7 TryAppendSelf answer).
  Local Notation active := (effectful_methods primitive 5 table).
  Local Notation machine := (named_machine (Name := string) active).
  Local Notation start := (initial_state ListPayload).
  Local Notation client := (size_program (Install (Override 7))).
  Local Notation checked := (method_result limit 5 answer).

  Definition method_exit (out : outcome nat) (σ : machine_state (sequence_state nat) nat) :=
    exit_valid objects out σ ∧ effective_slot σ.1 3 = Some (Override 7) ∧
    ∃ r, (r = Returned tt ∨ r = Raised 5) ∧ out = length_result (checked r) ∧
      payloads (storage σ.1) !! 3 =
        Some (receiver_header, Published ListPayload (contents_after 3 receiver_items r)).

  Theorem append_method_safe :
    adequate (Λ := machine) NotStuck client (start,None) method_exit.
  Proof.
    eapply lift_lowered; first reflexivity.
    apply (typed_state_adequacy active objects exampleΣ).
    iIntros (δ). iMod (bootstrap_sequence 5 (starting_heap ListPayload) 3 receiver_header
      ListPayload receiver_items exampleΣ) as (γ η) "(Hroots & Hw & Henv)".
    - apply check_closed_exact. vm_compute. reflexivity.
    - done.
    - by apply check_live_exact.
    - iModIntro. iExists γ, (sequence_extra 5 γ η),
        (initial γ η 3 receiver_header ListPayload receiver_items (Some StoredLength)),
        (append_method_post limit 5 γ η 3 receiver_header 7 answer receiver_items).
      iFrame "Hroots Hw Henv". iSplit; first done. iSplit.
      + iPureIntro. apply install_append_method.
      + iIntros (after out) "Hw HQ".
        iDestruct "HQ" as (r [Hr Hout]) "[Hseq %Hslot]".
        iDestruct (graph_exit objects exampleΣ γ (sequence_extra 5 γ η) after out
          with "Hw") as %Hvalid.
        iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "[Hs _]".
        iDestruct (payload_lookup with "Hs Hseq") as %Hrow.
        iDestruct "Hs" as "[%Hok _]".
        destruct (class_from_payload _ _ _ _ _ Hok Hrow) as (d & Hd & Hclass).
        iPureIntro. split; first done. split; last by exists r.
        by rewrite /effective_slot Hd Hclass.
  Qed.

  Definition method_client_run out after :=
    language.nsteps (Λ := machine) 3 ([client],(start,None)) []
      ([NamedFinished out],(after,pending_error out)).

  Lemma run_append_method r after :
    hook_action 5 TryAppendSelf 3 before_method r after ->
    method_client_run (length_result (checked r)) after.
  Proof.
    intros Hact. eapply named_prepend; first by eapply NCopyStep with (v := 3).
    eapply named_prepend.
    { by eapply NCallStep with (v := 3) (r := Returned tt) (after := before_method). }
    eapply named_prepend; last exact (language.nsteps_refl _).
    have -> : pending_error (length_result (checked r)) = Effects.pending (checked r)
      by destruct (checked r).
    eapply NLengthStep with (v := 3); first done.
    apply (method_dispatch primitive 5 table (Override 7) TryAppendSelf answer
      3 before_method _ _ eq_refl eq_refl). by exists r.
  Qed.

  Example append_failed_before_return :
    method_trace primitive TryAppendSelf answer 3 before_method (Raised 5) before_method 1 ∧
    method_client_run (Raised 5) before_method.
  Proof.
    have Herror : hook_action 5 TryAppendSelf 3 before_method (Raised 5) before_method.
    { exists receiver_header, receiver_items. split; first done. by right. }
    split.
    - exact (method_execution primitive _ answer _ _ _ _ Herror).
    - exact (run_append_method _ _ Herror).
  Qed.

  Example append_before_conversion :
    method_trace primitive TryAppendSelf answer 3 before_method (Returned answer) after_method 2 ∧
    method_client_run (length_result (convert_scalar limit 5 (Returned answer))) after_method.
  Proof.
    have Happend : hook_action 5 TryAppendSelf 3 before_method (Returned tt) after_method.
    { exists receiver_header, receiver_items. split; first done. by left. }
    split.
    - exact (method_execution primitive _ answer _ _ _ _ Happend).
    - exact (run_append_method _ _ Happend).
  Qed.
End Example.

Example successful_length_mutated :
  method_client_run 100%Z 7%Z (Returned 7%Z) after_method ∧
  payloads (storage after_method) !! 3 = Some (receiver_header, Published ListPayload [4;4;3]).
Proof. split; [exact (proj2 (append_before_conversion 100%Z 7%Z))|done]. Qed.

(* The same exception is pending on both exits. Only the second
   may rely on the new self-edge. *)
Example invalid_length_two_heaps :
  method_client_run 100%Z (-1)%Z (Raised 5) before_method ∧
  method_client_run 100%Z (-1)%Z (Raised 5) after_method ∧
  payloads (storage before_method) !! 3 ≠ payloads (storage after_method) !! 3.
Proof.
  split; first exact (proj2 (append_failed_before_return 100%Z (-1)%Z)).
  split; [exact (proj2 (append_before_conversion 100%Z (-1)%Z))|by vm_compute].
Qed.

Section Replacement.
  Local Open Scope string_scope.
  Local Notation model := (replacing_method 100%Z 5 7).
  Local Notation machine := (named_machine (Name := string) model).
  Local Notation start := (initial_state TuplePayload).

  Definition reads_through_alias chosen :=
    NCopy "y" "x" (NCall (Install (Override 7)) "y"
      (NBindLength "saved" "x" (NBindLength "fresh" "y" (NReturnScalar chosen)))).

  Definition replacement_exit expected (out : outcome nat) (σ : machine_state (sequence_state nat) nat) :=
    out = Returned expected ∧ exit_valid objects out σ ∧
    effective_slot σ.1 3 = Some StoredLength ∧
    payloads (storage σ.1) !! 3 = Some (receiver_header,Published TuplePayload receiver_items).

  Definition replacement_client chosen expected :=
    adequate (Λ := machine) NotStuck (NamedFrame [("x",3)] [] (reads_through_alias chosen))
      (start,None) (replacement_exit expected).

  Lemma replacement_safety chosen i expected :
    lower ["x"] [] (reads_through_alias chosen) =
      Some (Copy 0 (Call (Install (Override 7)) 0
        (BindLength 1 (BindLength 0 (ReturnScalar i))))) ->
    [2%Z;7%Z] !! i = Some expected ->
    replacement_client chosen expected.
  Proof.
    intros Hlower Hindex. eapply lift_lowered; first exact Hlower.
    apply (typed_state_adequacy model objects exampleΣ).
    iIntros (δ). iMod (bootstrap_sequence 5 (starting_heap TuplePayload) 3 receiver_header
      TuplePayload receiver_items exampleΣ) as (γ η) "(Hroots & Hw & Henv)".
    - apply check_closed_exact. vm_compute. reflexivity.
    - done.
    - by apply check_live_exact.
    - iModIntro. iExists γ, (sequence_extra 5 γ η),
        (initial γ η 3 receiver_header TuplePayload receiver_items (Some StoredLength)),
        (λ w out, (⌜out = Returned expected⌝ ∗
          evidence (aliases γ η 3 receiver_header TuplePayload receiver_items (Some StoredLength)) w)%I).
      iFrame "Hroots Hw Henv". iSplit; first done. iSplit.
      + iPureIntro. eapply measure_replacement; [done|done|].
        eapply TyReturnScalar; first exact Hindex. by iIntros (w) "$".
      + iIntros (after out) "Hw [-> Henv]".
        iDestruct (graph_exit objects exampleΣ γ (sequence_extra 5 γ η) after (Returned expected)
          with "Hw") as %Hvalid.
        iDestruct (select_alias with "Hw Henv") as %Hslot.
        iEval (rewrite alias_evidence) in "Henv". iDestruct "Henv" as "[Hseq _]".
        iDestruct (observe_sequence with "Hw Hseq") as %[_ Hrow]. done.
  Qed.

  Example self_replacement_saved : replacement_client "saved" 7%Z.
  Proof. by apply (replacement_safety _ 1). Qed.

  Example self_replacement_fresh : replacement_client "fresh" 2%Z.
  Proof. by apply (replacement_safety _ 0). Qed.
End Replacement.
