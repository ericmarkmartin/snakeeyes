From SnakeEyes.Runtime Require Import Result Effects Length Truth SequenceStorage.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Decision DecisionTrace FrameExecution
  TruthPriority TruthRun MeasuredUpdate Sequences Select SelectReport
  DrainProfile DrainProgram DrainResults.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Reference Truth Size.
From SnakeEyes.CPython Require Import TruthCode TruthOps TruthDispatch Truth
  SizeDispatch Size Retain.
From SnakeEyes.Examples.Length Require Import Code Proof PairedSelection SelectionDispatch GuardPair.

(* Specialize the generated clients to the same method as the
   Palladium proofs. Both APIs see exactly the same effectful slot.
   The slot's C implementation remains an assumption of the API. *)
Section Drain.
  Context `{!refinedcG Σ, Countable Id}.
  Variable runtime : sequence_state Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable fault x : Id.
  Variable hd : sequence_header Id.
  Variable w : sequence_state Id.
  Variable items : list Id.
  Hypothesis ready : drain_input x hd w items.
  Local Notation limit := (max_int ssize_t).
  Local Notation m := (saved_count_model limit fault x).
  Local Notation ask := (count_question m).
  Local Notation profile := (saved_count_profile limit fault x hd).
  Local Notation answer := (tested_count m fault items).
  Local Notation final := (tested_world m fault x hd w items).
  Local Notation scalar := (guarded_scalar answer).
  Local Notation lookup := (lookup_length m).
  Local Notation missing := (missing_length m).
  Local Notation count := (invoke_length m).
  Local Notation truth_api :=
    (truth_spec (count_slots m) no_boolean_method count runtime receiver IsTrue).
  Local Notation length_api := (size_spec lookup missing count runtime receiver).
  Local Notation arg p x := (live_argument receiver p (Some x)).

  Definition drain_guard_reply p v : iProp Σ :=
    (⌜decision_run m ask (enter [x] [] guarded_length) (w,None)
        (truth_steps answer) scalar (final,pending_error scalar)⌝ ∗
      ⌜val_to_Z v ssize_t = Some (encode_result id (-1) scalar).1⌝ ∗
      receiver p x ∗ runtime final (pending_error scalar))%I.

  Lemma draining_guard p v :
    guarded_reply m ask runtime receiver p x w v -∗ drain_guard_reply p v.
  Proof.
    iDestruct 1 as (k out after Hrun) "H".
    destruct (proj1 (guarded_drain_exact m fault x hd w items ltac:(done) profile
      ready k out after) Hrun) as (-> & -> & ->). by iFrame.
  Qed.

  Theorem wp_draining_guard client truth size p :
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    truth_api truth -∗ length_api size -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ drain_guard_reply p }}.
  Proof.
    iIntros "Hclient Htruth Hsize Hp Hw".
    iPoseProof (wp_guarded_pair (count_slots m) no_boolean_method count count
      (invoke_callback m) (read_payload m) (exception_instance m) runtime receiver
      lookup missing client truth size p x w with "Hclient Htruth Hsize Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". by iApply draining_guard.
  Qed.

  Variable how : connect.
  Variable y : Id.
  Variable p q : loc.
  Local Notation picked := (picked_operand m fault x items how y).
  Local Notation location b := (selected_identity how p q b).
  Local Notation object b := (selected_identity how x y b).
  Local Notation observed z := (measured_operand fault x z).

  (* The original arguments and the new reference can all alias.
     Borrow one input for the read and return both to the client. *)
  Lemma lend_selected b :
    arg p x -∗ arg q y -∗ receiver (location b) (object b) ∗
      (receiver (location b) (object b) -∗ arg p x ∗ arg q y).
  Proof.
    iIntros "[%Hp Hp] [%Hq Hq]". destruct how, b; rewrite /selected_identity /=;
      iFrame; by iIntros "$".
  Qed.

  Definition after_read b v u : iProp Σ :=
    (⌜frame_steps m (Running [object b] (ReturnLength 0)) (final,None)
       1 (Finished (observed (object b))) (final,pending_error (observed (object b)))⌝ ∗
     ⌜val_to_Z u ssize_t = Some (encode_result id (-1) (observed (object b))).1⌝ ∗
     arg p x ∗ arg q y ∗ optional_ref owned (Some (object b)) v ∗
     runtime final (pending_error (observed (object b))))%I.

  Definition resume_choice client v (r : api_result bool Id) : iProp Σ :=
    match r with
    | Returned b => (⌜val_to_loc v = Some (location b)⌝ ∗
        WP call_ptr client (location b) {{ after_read b v }})%I
    | Raised e => (⌜val_to_loc v = Some NULL_loc⌝ ∗
        arg p x ∗ arg q y ∗ runtime final (Some e))%I
    end.

  Lemma selected_read client size b v :
    answer = Returned b ->
    fntbl_entry client (impl_client_length size) -∗ length_api size -∗
    arg p x -∗ arg q y -∗ optional_ref owned (Some (object b)) v -∗ runtime final None -∗
    WP call_ptr client (location b) {{ after_read b v }}.
  Proof.
    iIntros (Hb) "Hclient #Hsize Hp Hq Howned Hw".
    iDestruct (lend_selected b with "Hp Hq") as "[Hborrow Hrestore]".
    iApply (wp_client_length with "Hclient").
    iApply (wp_wand with "(Hsize Hborrow Hw)"). iIntros (u) "H".
    iDestruct "H" as (n err after Hu Hcall) "[Hborrow Hw]".
    iDestruct ("Hrestore" with "Hborrow") as "[Hp Hq]".
    destruct Hcall as (out & Hlength & Hencode).
    have Hfinal := test_succeeded m fault x hd w items b Hb.
    have Hstep : size_action m (object b) (clear_payload w x hd) out after
      by rewrite -Hfinal.
    destruct (remeasure m fault x hd w items ltac:(done) profile ready _ _ _ Hstep)
      as [Hout Hafter]. rewrite -Hfinal in Hafter. subst after.
    iSplit.
    - iPureIntro. apply measure_frame. split; first done. exists out. done.
    - rewrite -Hout. destruct out; inversion Hencode; subst; by iFrame.
  Qed.

  Definition drain_choice_reply client v : iProp Σ :=
    (⌜selected_run m ask [y;x] (short_circuit how tt) w (select_steps answer) picked final⌝ ∗
     resume_choice client v answer)%I.

  (* The next wrapper runs at the returned pointer and keeps its
     reference even if the measurement raises. An error during
     selection skips the second call completely. *)
  Lemma resume_paired client size v :
    fntbl_entry client (impl_client_length size) -∗ length_api size -∗
    paired_selection m (count_slots m) no_boolean_method count runtime receiver owned
      how p q x y w v -∗ drain_choice_reply client v.
  Proof.
    iIntros "Hclient Hsize H".
    iDestruct "H" as (r after [Htest Hrun]) "(%Hv & Hp & Hq & Href)".
    apply (draining_truth m fault x hd profile w items ready) in Htest as [-> ->].
    fold answer in Hrun, Hv. fold final in Hrun.
    iEval (fold answer) in "Href". iEval (fold final) in "Href".
    iSplit; first done.
    destruct answer as [b|e] eqn:Hb.
    - iSplit; first done. iDestruct "Href" as "[Howned Hw]".
      by iApply (selected_read client size b v Hb with "Hclient Hsize Hp Hq Howned Hw").
    - iDestruct "Href" as "[_ Hw]". by iFrame.
  Qed.

  Theorem wp_draining_choice choose truth promote client size :
    select_entry how choose truth promote -∗ truth_api truth -∗
    newref_spec runtime receiver owned promote -∗
    fntbl_entry client (impl_client_length size) -∗ length_api size -∗
    arg p x -∗ arg q y -∗ runtime w None -∗
    WP call_pair choose p q {{ drain_choice_reply client }}.
  Proof.
    iIntros "Hchoose Htruth Hpromote Hclient Hsize Hp Hq Hw".
    iPoseProof (wp_paired_selection m (count_slots m) no_boolean_method count
      runtime receiver owned how p q x y w choose truth promote
      with "Hchoose Htruth Hpromote Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    by iApply (resume_paired with "Hclient Hsize H").
  Qed.
  (* The concrete dispatchers have separate tables and code addresses.
     Only their effective behavior on this profile must coincide. *)
  Definition drain_dispatch truth size : iProp Σ :=
    (∃ tenv senv methods fail bool_code truth_code size_code,
       ⌜Size.lookup methods ObjectSize = lookup ∧ Size.missing methods fail ObjectSize = missing⌝ ∗
       truth_heap (count_slots m) bool_code truth_code runtime receiver tenv ∗
       truth_handlers (count_slots m) bool_code truth_code no_boolean_method count runtime receiver ∗
       fntbl_entry truth (truth_body tenv) ∗ fntbl_entry (type_api tenv) impl_Py_TYPE ∗
       dependencies methods size_code fail count runtime receiver senv ∗
       fntbl_entry size (size_body ObjectSize senv) ∗
       fntbl_entry (mapping_size senv) (size_body MappingSize senv))%I.

  Theorem wp_draining_guard_dispatch client truth size :
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    drain_dispatch truth size -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ drain_guard_reply p }}.
  Proof.
    iIntros "Hclient Hservices Hp Hw".
    iDestruct "Hservices" as (tenv senv methods fail bc tc sc [Hl Hm])
      "(Hheap & Hhandlers & Htruth & Htype & Hdeps & Hsize & Hmap)".
    iPoseProof (wp_guarded_dispatch (count_slots m) no_boolean_method count count
      (invoke_callback m) (read_payload m) (exception_instance m) runtime receiver
      methods fail bc tc sc tenv senv client truth size p x w
      with "Hclient Hheap Hhandlers Htruth Htype Hdeps Hsize Hmap Hp Hw") as "H".
    iEval (rewrite Hl Hm) in "H".
    iApply (wp_wand with "H"). iIntros (v) "H". by iApply draining_guard.
  Qed.

  Theorem wp_draining_choice_dispatch choose truth promote client size :
    select_entry how choose truth promote -∗ fntbl_entry client (impl_client_length size) -∗
    drain_dispatch truth size -∗ promote_code promote -∗
    argument_counts runtime receiver owned -∗ arg p x -∗ arg q y -∗ runtime w None -∗
    WP call_pair choose p q {{ drain_choice_reply client }}.
  Proof.
    iIntros "Hchoose Hclient Hservices Hpromote Hcounts Hp Hq Hw".
    iDestruct "Hservices" as (tenv senv methods fail bc tc sc [Hl Hm])
      "(Hheap & Hhandlers & Htruth & Htype & Hdeps & Hsize & Hmap)".
    iPoseProof (wp_PyObject_Size methods sc fail count runtime receiver senv size
      with "Hdeps Hsize Hmap") as "Hlength".
    iEval (rewrite Hl Hm -size_spec_equiv) in "Hlength".
    iPoseProof (wp_selection_dispatch m (count_slots m) bc tc no_boolean_method count
      runtime receiver owned tenv how choose truth promote p q x y w
      with "Hchoose Hheap Hhandlers Htruth Htype Hpromote Hcounts Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    by iApply (resume_paired with "Hclient Hlength H").
  Qed.
End Drain.
