From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Refinement
  Sequences Length Items Initialization ReturnObject ReturnResources ReturnTyping ReturnCalls
  ReturnSafety ReturnUpdate ReturnSequences ListEdits ListPop PopRules GuardedAction
  RelativeIndex RelativePop.

(* A successful read precedes each attempted deletion. While the
   handler runs it also owns roots for the old value and caught fault.
   Only the fresh result crosses the return boundary. *)
Definition retry_pop (n : Z) : code (result_call Z) :=
  BindItem 0 n (TryCall (Invoke n) 1 (ReturnObject 0)
    (BindItem 2 n (Call (Invoke n) 3 (ReturnObject 0)))).

Section Proof.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable fallible : bool.
  Variable x y : Id.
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
  Hypothesis Hhit : at_index items i = Some y.

  Context (Σ : gFunctors) `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.

  Section Rules.
    Variable k : option length_slot.
    Variable γ : object_names.
    Variable η : gname.
    Local Notation aux := (sequence_extra fault γ η).
    Local Notation start := (initial γ η x header ListPayload items k).
    Local Notation saved xs := (loaded γ η y x header ListPayload xs k).
    Local Notation Q := (post γ η k).
    Local Notation keep z Γ := ((z,unknown)::Γ).
    Local Notation caught e := (keep e (saved items)).
    Local Notation failed e := (e = fault ∧ fallible = true).
    Implicit Types (Γ : environment Σ (sequence_state Id) Id).

    Local Lemma keep_evidence z Γ w :
      evidence (keep z Γ) w ⊣⊢ evidence Γ w.
    Proof. by rewrite /evidence big_sepL_cons /= left_id. Qed.

    (* Operations can see the same row under different stacks of
       roots. An unrefined local adds no second payload permission. *)
    Lemma retry_read token Γ :
      (∀ w, evidence Γ w ⊣⊢ evidence start w) ->
      operation_typed γ token objects aux (read_payload active n) Γ x
        (object_post γ (λ z, keep z Γ) (λ z, z = y) (on_raise Q)).
    Proof.
      intros Henv. eapply (operation_on row γ objects aux (item_action fault i)).
      - apply (relative_implements (item_action fault) n header ListPayload items).
      - iIntros (w) "_ Hw HΓ". iEval (rewrite Henv /evidence /initial big_sepL_singleton /=) in "HΓ".
        iDestruct "HΓ" as "[Hpub _]". iDestruct (observe_sequence with "Hw Hpub") as %[_ Hrow].
        done.
      - intros δ. eapply operation_evidence.
        + apply (item_operation limit fault γ η δ x header ListPayload items k i (on_raise Q)).
          by rewrite Hhit.
        + intros w. by rewrite Henv.
        + intros w [z|e]; last done. rewrite /object_post /loaded !keep_evidence Henv Hhit.
          iIntros "(%Hz & $ & $)". iPureIntro. congruence.
    Qed.

    Definition retry_error w (r : outcome Id) : iProp Σ :=
      (⌜r = Raised fault ∧ fallible = true⌝ ∗ evidence (saved items) w)%I.

    Lemma retry_erase token :
      operation_typed γ token objects aux (invoke_callback active n) (saved items) x
        (try_post (saved changed) (λ e, caught e) True (λ e, failed e)).
    Proof.
      eapply (operation_on row γ objects aux (erase i)).
      - apply (relative_implements (λ j, erase j) n header ListPayload items).
      - iIntros (w) "_ Hw HΓ". iEval (rewrite loaded_evidence) in "HΓ".
        iDestruct "HΓ" as "[Hpub _]". iDestruct (observe_sequence with "Hw Hpub") as %[_ Hrow].
        done.
      - intros δ. eapply operation_evidence.
        + apply (erase_operation fault fallible γ η δ x y header items k (cut_one i) retry_error).
          by iIntros (Hfail w) "$".
        + by iIntros.
        + intros w [[]|e]; first by iIntros "$".
          rewrite /call_post /try_post /retry_error keep_evidence.
          iIntros "[%Hbad $]". iPureIntro. destruct Hbad as [[= ->] Hfail]. done.
    Qed.

    Lemma retry_pop_typed δ :
      object_typed active γ δ objects aux start [] (retry_pop n) Q.
    Proof.
      eapply return_item with (x := x) (D := λ z, keep z start) (P := λ z, z = y);
        [done|by intros token; apply retry_read|done|].
      intros z ->.
      eapply return_try with (x := x) (Δ := saved changed)
        (D := λ e, caught e) (N := True) (P := λ e, failed e);
        [done|done|by intros w e|by apply retry_erase|done| |].
      - intros _. apply type_return_object with (x := y); first done. intros w.
        rewrite loaded_evidence /update_post. iIntros "$". iPureIntro. left.
        by rewrite /item_result Hhit.
      - intros e He.
        eapply return_item with (x := x) (D := λ z, keep z (caught e)) (P := λ z, z = y);
          [done| |done|].
        + intros token. apply retry_read. intros w. by rewrite /loaded !keep_evidence.
        + intros z ->.
          eapply return_call with (x := x) (Δ := keep y (keep e (saved changed)));
            [done|done| |].
          * intros token. eapply operation_evidence; first apply retry_erase.
            -- intros w. by rewrite !keep_evidence.
            -- intros w [[]|err].
               ++ rewrite /try_post /call_post !keep_evidence. by iIntros "[_ $]".
               ++ rewrite /try_post /call_post keep_evidence /on_raise /update_post loaded_evidence.
                  iIntros "[%Hbad $]". iPureIntro. destruct Hbad as [-> Hfail].
                  by right.
          * apply type_return_object with (x := y); first done. intros w.
            rewrite 2!keep_evidence loaded_evidence /update_post.
            iIntros "$". iPureIntro. left. by rewrite /item_result Hhit.
    Qed.
  End Rules.

  Context `{!invGpreS Σ}.

  Theorem retry_pop_safety h slot :
    heap_closed h -> object_at h x (sequence_record header (Published ListPayload items)) ->
    live h fault ->
    adequate (Λ := palladium (return_model active)) NotStuck
      (Running [x] (retry_pop n))
      ((sequence_start_with slot h x header ListPayload items,None),None)
      (object_exit objects (update_exit_with x header items changed accepts slot)).
  Proof.
    intros Hclosed Hx Hfault.
    eapply (sequence_returns_with fault h x header ListPayload items Σ active slot)
      with (Q := λ γ η, post γ η (Some slot)); [done|done|done|apply retry_pop_typed|].
    iIntros (γ η w out) "Hw _ HQ".
    by iApply (update_post_with fault x header items changed accepts with "Hw HQ").
  Qed.
End Proof.
