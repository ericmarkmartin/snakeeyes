From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Items Initialization ReturnObject ReturnResources ReturnTyping ReturnCalls ReturnSafety ReturnUpdate
  ReturnSequences ListEdits ListPop PopRules GuardedAction RelativeIndex.
From iris.program_logic Require Import adequacy.

(* The only input to this program is the requested index. The model
   resolves it at each step using the actual published count. The
   structural read preserves the payload until the callback begins. *)
Definition relative_pop (n : Z) := read_update_return n n.

Section Proof.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable fallible : bool.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Local Notation i := (pop_index (length items) n).
  Local Notation active := (relative_model limit fault fallible).
  Local Notation changed := (without_item items i).
  Local Notation accepts := (pop_outcome fault fallible items i).
  Local Notation post := (update_post x header items changed accepts).
  Local Notation row := (published_row header ListPayload items).
  Local Notation erase j := (erase_action fault fallible (cut_one j)).

  Context (Σ : gFunctors) `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.

  Lemma relative_pop_typed k γ η δ :
    object_typed active γ δ objects (sequence_extra fault γ η)
      (initial γ η x header ListPayload items k) [] (relative_pop n) (post γ η k).
  Proof.
    eapply (read_update_at active fault x header items changed i accepts).
    - intros y w. apply (relative_exact (item_action fault) n header ListPayload items).
    - by left.
    - intros y token Hy.
      eapply (operation_on row γ objects (sequence_extra fault γ η) (erase i)).
      + apply (relative_implements (λ j, erase j) n header ListPayload items).
      + iIntros (w) "_ Hw Henv". iEval (rewrite loaded_evidence) in "Henv".
        iDestruct "Henv" as "[Hpub _]". iDestruct (observe_sequence with "Hw Hpub") as %[_ Hrow].
        done.
      + intros δ'. apply erase_operation. intros Hfail w.
        rewrite loaded_evidence /on_raise /update_post /=.
        iIntros "$". iPureIntro. by right.
  Qed.

  Context `{!invGpreS Σ}.

  Theorem relative_pop_safety h slot :
    heap_closed h -> object_at h x (sequence_record header (Published ListPayload items)) ->
    live h fault ->
    adequate (Λ := palladium (return_model active)) NotStuck
      (Running [x] (relative_pop n))
      ((sequence_start_with slot h x header ListPayload items,None),None)
      (object_exit objects (update_exit_with x header items changed accepts slot)).
  Proof.
    intros Hclosed Hx Hfault.
    eapply (sequence_returns_with fault h x header ListPayload items Σ active slot)
      with (Q := λ γ η, post γ η (Some slot)); [done|done|done|apply relative_pop_typed|].
    iIntros (γ η w out) "Hw _ HQ".
    by iApply (update_post_with fault x header items changed accepts with "Hw HQ").
  Qed.
End Proof.

Section Traces.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable fallible : bool.
  Variable x : Id.
  Variable w : sequence_state Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Local Notation i := (pop_index (length items) n).
  Local Notation active := (relative_model limit fault fallible).

  Theorem realize_relative_pop out :
    published_row header ListPayload items x w ->
    pop_outcome fault fallible items i out ->
    nsteps (Λ := palladium (return_model active)) (pop_cost items i out)
      ([Running [x] (relative_pop n)], ((w,None),None)) []
      ([Finished (result_status out)],
        ((pop_after x w header items i out,result_channel out),pending_error out)).
  Proof.
    intros Hrow.
    apply (realize_pop_as fault fallible x w header items i active n n); first done.
    - apply (relative_exact (item_action fault) n header ListPayload items x w Hrow).
    - apply (relative_exact (λ j, erase_action fault fallible (cut_one j))
        n header ListPayload items x w Hrow).
  Qed.
End Traces.
