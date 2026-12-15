From Stdlib Require Import String ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Objects CheckGraph Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Refinement
  Sequences Length Initialization Safety Examples Named Lowering Correspondence Callbacks Items
  ActionUpdate Append SlotProgram MethodEffect MethodAppend MethodExamples ReturnObject
  ReturnResources ReturnTyping ReturnCalls ReturnSafety ReturnSequences ReturnExamples ReturnScalarCall.

Local Open Scope string_scope.

(* The index names a position absent at entry. Only the method's
   successful append justifies reading this item. *)
Definition method_item : named string (result_call hook) :=
  NCopy "alias" "x" (NCall (Invoke (Install (Override 7))) "alias"
    (NBindLength "n" "x" (NBindItem "picked" "x" 2 (NReturnObject "picked")))).

Definition method_item_code :=
  Copy 0 (Call (Invoke (Install (Override 7))) 0
    (BindLength 1 (BindItem 1 2 (ReturnObject 0)))).

Lemma method_item_compiles : lower ["x"] [] method_item = Some method_item_code.
Proof. done. Qed.

Definition item_model limit :=
  effectful_methods (sequence_model limit 5) 5 (replace_override 7 TryAppendSelf 7%Z).

Definition indexed_items (out : api_result nat nat) :=
  match out with Returned _ => [4;4;3] | Raised _ => receiver_items end.

Section Proof.
  Variable limit : Z.
  Hypothesis representable : (7 <= limit)%Z.
  Context {Σ : gFunctors} `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_varG Σ (machine_state (sequence_state nat) nat),
    !ghost_varG Σ (machine_state (result_world (sequence_state nat) nat) nat)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation active := (item_model limit).
  Local Notation known := (Some (Override 7)).
  Local Notation both xs := (aliases γ η 3 receiver_header ListPayload xs known).
  Local Notation aux := (sequence_extra 5 γ η).

  Definition item_post w out : iProp Σ :=
    (⌜out = Returned 3 ∨ out = Raised 5⌝ ∗
      sequence_type γ η receiver_header ListPayload (indexed_items out) known w 3)%I.

  Lemma append_and_measure token :
    operation_typed γ token objects aux (size_action active) (both receiver_items) 3
      (bind_post active (λ _, both [4;4;3]) (λ z, z = 7%Z) (on_raise item_post)).
  Proof.
    eapply operation_evidence.
    - apply typed_by_update.
      apply (update_append_method limit 5 γ η 3 receiver_header 7 7%Z receiver_items).
    - done.
    - iIntros (w out) "H". iDestruct "H" as (r [Hr Hout]) "Hseq". destruct Hr as [->| ->].
      + change (length_result out = length_result (checked_length limit 5 7)) in Hout.
        rewrite (Sequences.checked_value limit 5 7 representable) in Hout.
        destruct out as [len|e]; last discriminate. injection Hout as Hlen.
        rewrite /bind_post alias_evidence. by iFrame.
      + change (length_result out = Raised 5) in Hout.
        destruct out as [len|e]; first discriminate. injection Hout as ->.
        iSplit; last done. by iPureIntro; right.
  Qed.

  Local Lemma item_alias y w :
    evidence ((y,unknown)::both [4;4;3]) w ⊣⊢ evidence (both [4;4;3]) w.
  Proof. by rewrite /evidence big_sepL_cons /= left_id. Qed.

  Lemma method_item_typed :
    object_typed active γ δ objects aux
      (initial γ η 3 receiver_header ListPayload receiver_items (Some StoredLength))
      [] method_item_code item_post.
  Proof.
    eapply return_copy with (x := 3); first done.
    eapply return_call with (x := 3) (Δ := both receiver_items); [done|done| |].
    { intros token. apply slot_operation. apply install_effective. }
    eapply return_bind_length with (x := 3) (D := λ _, both [4;4;3]) (P := λ z, z = 7%Z);
      [done|apply append_and_measure|done|].
    intros z Hz. eapply return_item with (x := 3) (P := λ y, at_index [4;4;3] 2 = Some y)
      (D := λ y, (y,unknown)::both [4;4;3]); [done| |done|].
    - intros token. eapply operation_evidence.
      + apply (item_operation limit 5 γ η token 3 receiver_header ListPayload
          [4;4;3] known 2 (on_raise item_post)). by intros Hmiss.
      + intros w. rewrite alias_evidence /initial /evidence big_sepL_singleton. done.
      + intros w [y|e]; last done. rewrite /object_post loaded_evidence item_alias alias_evidence. done.
    - intros y Hy. change (Some 3 = Some y) in Hy. injection Hy as <-.
      apply type_return_object with (x := 3); first done. intros w.
      rewrite item_alias alias_evidence.
      iIntros "Hseq". iSplit; last done. by iPureIntro; left.
  Qed.
End Proof.

Definition item_exit w out :=
  (out = Returned 3 ∨ out = Raised 5) ∧ effective_slot w 3 = Some (Override 7) ∧
  payloads (storage w) !! 3 = Some (receiver_header, Published ListPayload (indexed_items out)).

Theorem method_item_safe limit :
  (7 <= limit)%Z ->
  adequate (Λ := named_machine (Name := string) (return_model (item_model limit))) NotStuck
    (NamedFrame [("x",3)] [] method_item) ((initial_state ListPayload,None),None)
    (object_exit objects item_exit).
Proof.
  intros Hlimit. eapply lift_lowered; first apply method_item_compiles.
  eapply (sequence_returns 5 (starting_heap ListPayload) 3 receiver_header ListPayload
    receiver_items return_exampleΣ (item_model limit)) with (Q := item_post).
  - by apply check_closed_exact.
  - done.
  - by apply check_live_exact.
  - intros γ η δ. exact (method_item_typed limit Hlimit γ η δ).
  - iIntros (γ η w out) "Hw _ (%Hout & Hpub & %Hslot)".
    iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "[Hs _]".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow. iDestruct "Hs" as "[%Hok _]".
    destruct (class_from_payload _ _ _ _ _ Hok Hrow) as (d & Hd & Hclass).
    iPureIntro. split; first done. split; last done. by rewrite /effective_slot Hd Hclass.
Qed.
