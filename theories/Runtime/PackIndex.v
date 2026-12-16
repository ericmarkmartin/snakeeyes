From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Indexed Construction
  SequenceStorage BuilderProfile BuilderArray GraphTuple TuplePack Packing RepeatCall.

Section Projection.
  Context {W O E : Type}.
  Variable table : array_model W O E.
  Variable first : effect W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable items : list O.

  Definition read_index n : effect W O E := λ w, array_read table items w n.
  Definition project n := chain first (λ t, cleanup release t (read_index n)).

  Definition reveals w :=
    ∀ t mid, first w (Returned t) mid -> contents table TuplePayload mid t = Some items.

  Lemma failed w e mid n :
    effect_at first w (Raised e) mid -> effect_at (project n) w (Raised e) mid.
  Proof. apply chain_error_at. Qed.

  Lemma successful_build w t mid n out after last :
    effect_at first w (Returned t) mid ->
    effect_at (read_index n) mid out after ->
    (∀ final, release t (pending out) after final <-> final = last) ->
    effect_at (project n) w out last.
  Proof.
    intros Hpack Hget Hdrop.
    eapply chain_success_at; first exact Hpack.
    eapply cleanup_at; [exact Hget|exact Hdrop].
  Qed.
End Projection.

Lemma packing_reveals {W O E} (m : tuple_model W O E) items w :
  reveals (arrays (construction m)) (pack m items) items w.
Proof. intros t mid. apply packed_contents. Qed.

Lemma two_positions {O} (x : O) n :
  at_index [x;x] n = if bool_decide (0 ≤ n < 2)%Z then Some x else None.
Proof.
  rewrite /at_index. destruct (Z.ltb_spec n 0); case_bool_decide; try done; try lia.
  - have Hn : n = 0%Z ∨ n = 1%Z by lia. destruct Hn as [-> | ->]; done.
  - apply nth_error_None. simpl. lia.
Qed.

Section Graph.
  Context `{Countable Id, !Infinite Id}.
  Variable policy : builder_profile Id.
  Variable empty : Id.
  Local Notation view := (arrays (builder_model policy)).
  Local Notation initial := (packing policy empty).

  Definition projection items n := project view (initial items) no_change items n.
  Definition selected items n :=
    tuple_answer (array_fault policy OutOfBounds) (at_index items n).
  Definition answer items w n :=
    match (predict policy empty items w).1 with
    | Returned _ => selected items n
    | Raised e => Raised e
    end.

  Lemma visible items w :
    items ≠ [] -> reveals view (initial items) items w.
  Proof.
    intros Hne t mid [Ht ->]. destruct items as [|x xs]; first done.
    rewrite /predict in Ht. rewrite /predict.
    destruct (over_budget policy (x :: xs)); first done.
    injection Ht as ->. eapply public_contents. apply public_ready.
  Qed.

  Theorem exact_projection items w n :
    effect_at (projection items n) w (answer items w n) (predict policy empty items w).2.
  Proof.
    have Hp : effect_at (initial items) w (predict policy empty items w).1
      (predict policy empty items w).2 by apply exact_packing.
    unfold answer.
    destruct (predict policy empty items w) as [[t|e] mid]; last by eapply failed; exact Hp.
    eapply successful_build; first exact Hp.
    - intros out after. apply storage_read_exact.
    - done.
  Qed.

  (* Allocation failure wins even for an invalid index. Indexing with
     PyTuple_GetItem never adjusts negative indices. *)
  Theorem repeat_outcome x w n :
    (answer [x;x] w n, (predict policy empty [x;x] w).2) =
      if bool_decide (payload_limit policy TuplePayload < 2)%Z then
        (Raised (build_fault policy AllocationFailed), w)
      else
        (if bool_decide (0 ≤ n < 2)%Z then Returned x
         else Raised (array_fault policy OutOfBounds), assembled policy [x;x] w).
  Proof.
    unfold answer, selected, predict. rewrite two_positions.
    change (over_budget policy [x;x]) with
      (bool_decide (payload_limit policy TuplePayload < 2)%Z).
    destruct (bool_decide (payload_limit policy TuplePayload < 2)%Z); first done.
    by destruct (bool_decide (0 ≤ n < 2)%Z).
  Qed.
End Graph.
