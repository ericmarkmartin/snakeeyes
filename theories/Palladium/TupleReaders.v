From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Resources Pending Typing Sequences Length
  Identity IdentityGuard Projection SharedReaders ReturnObject ReturnTyping ReturnCalls FrameTyping.

(* A capturing callback requires the chosen identity. The validator
   catches a mismatch and re-raises it to its caller. The second reader
   translates a mismatch into zero. Neither catches an index miss. *)
Definition validate_item (i : Z) : code (result_call paired_call) :=
  BindItem 0 i (TryCall (Invoke (RequireIdentity Second)) 0
    (ReturnObject 1) (RaiseLocal 0)).

Definition test_item (j : Z) : code paired_call :=
  BindItem 0 j (TryCall (RequireIdentity Second) 0
    (ReturnConstant 1) (ReturnConstant 0)).

Section Readers.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault x wanted : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable i j : Z.
  Local Notation active := (paired_model limit fault (x,wanted)).
  Local Notation matches := (at_index items i = Some wanted).

  Definition validation : api_result Id Id :=
    if decide matches then Returned x else Raised fault.

  Definition test_answer : outcome Id :=
    match at_index items j with
    | None => Raised fault
    | Some z => if decide (z = wanted) then Returned 1%Z else Returned 0%Z
    end.

  Definition readers_answer := if decide matches then test_answer else Raised fault.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
  Variable γ : object_names.
  Variable η δ ε : gname.
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation access q := (reader γ η x header TuplePayload items q).
  Local Notation both p q := (readers γ η x header TuplePayload items p q).
  Local Notation loaded q y := ((y,unknown)::access q).
  Local Notation caught q y e := ((e,unknown)::loaded q y).
  Local Notation row q := (published γ η x q header TuplePayload items).
  Local Notation ensures q result :=
    (read_post γ η x header TuplePayload items q (λ _ out, out = result)).

  Local Lemma unrefined y (Γ : environment Σ (sequence_state Id) Id) w :
    evidence ((y,unknown)::Γ) w ⊣⊢ evidence Γ w.
  Proof. by rewrite /evidence big_sepL_cons /= left_id. Qed.

  Theorem validate_typed q :
    object_typed active γ δ objects aux (access q) [] (validate_item i) (ensures q validation).
  Proof.
    eapply (return_projection γ η active fault δ _ _ 0 x q header TuplePayload items i);
      [done|done|apply reader_loan| |].
    - intros Hmiss w. rewrite reader_evidence. iIntros "Hrow". iFrame "Hrow".
      iPureIntro. rewrite /validation decide_False; [done|congruence].
    - intros y Hhit.
      eapply return_try with (x := y) (Δ := loaded q y) (D := λ e, caught q y e)
        (N := y = wanted) (P := λ e, e = fault ∧ y ≠ wanted);
        [done|done|done| |done| |].
      + intros token. apply (compare_identity fault γ η token (x,wanted) _ Second).
      + intros ->. apply type_return_object with (x := x); first done.
        intros w. rewrite unrefined reader_evidence. iIntros "Hrow". iFrame "Hrow".
        iPureIntro. by rewrite /validation decide_True.
      + intros e [-> Hne]. eapply return_raise with (e := fault); [done|done| |].
        * by iIntros (w) "_ _".
        * intros w. rewrite !unrefined reader_evidence. iIntros "Hrow". iFrame "Hrow".
          iPureIntro. rewrite /validation decide_False; [done|congruence].
  Qed.

  Theorem test_typed q :
    typed active γ ε objects aux (access q) (test_item j) (ensures q test_answer).
  Proof.
    eapply (bind_projection γ η active fault ε _ _ 0 x q header TuplePayload items j);
      [done|done|apply reader_loan| |].
    - intros Hmiss w. rewrite reader_evidence. iIntros "Hrow". iFrame "Hrow".
      iPureIntro. by rewrite /test_answer Hmiss.
    - intros y Hhit.
      eapply TyTryCall with (x := y) (Δ := loaded q y) (D := λ e, caught q y e)
        (N := y = wanted) (P := λ e, e = fault ∧ y ≠ wanted);
        [done|done|done| |done| |].
      + apply (compare_identity fault γ η ε (x,wanted) _ Second).
      + intros ->. apply TyConstant. intros w. rewrite unrefined reader_evidence.
        iIntros "Hrow". iFrame "Hrow". iPureIntro. by rewrite /test_answer Hhit decide_True.
      + intros e [-> Hne]. apply TyConstant. intros w. rewrite !unrefined reader_evidence.
        iIntros "Hrow". iFrame "Hrow". iPureIntro. by rewrite /test_answer Hhit decide_False.
  Qed.

  Theorem tuple_readers_typed p q :
    linked_typed active γ δ ε objects aux (both p q) (validate_item i) (test_item j)
      (ensures (p+q)%Qp readers_answer).
  Proof.
    eapply share_readers with (P := λ _ r, r = validation); first apply validate_typed.
    - intros w y Heq. rewrite /validation in Heq. rewrite /readers_answer.
      destruct (decide matches); last done. injection Heq as ->. split; first done.
      apply test_typed.
    - intros w e Heq. rewrite /validation in Heq. rewrite /readers_answer.
      destruct (decide matches); first done. by injection Heq as ->.
  Qed.
End Readers.
