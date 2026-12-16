From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed Construction Result Slices
  SequenceStorage SequenceProducts SequenceDispatch.
From SnakeEyes.CPython Require Import TupleCollectModel TupleSliceBounds.

Local Open Scope Z_scope.

Section Model.
  Context `{Countable Id, E : Type}.
  Variable effects : sequence_effects Id E.
  Variable empty : Id.
  Local Notation state := (sequence_world Id).
  Local Notation tpl := (family_class effects TuplePayload).
  Implicit Types (x : Id) (w after : state) (ys : list Id)
    (h : sequence_header Id) (out : api_result Id E) (i j : Z).

  Definition cut_reuse h ys i j :=
    bool_decide (cut_lower i = 0) &&
    bool_decide (cut_upper (length ys) i j = length ys) &&
    bool_decide (sequence_class h = tpl).

  Definition cut_outcome w x h ys i j out after :=
    if cut_reuse h ys i j then out = Returned x ∧ after = w
    else tuple_materialized effects empty w (segment ys i j) out after.

  Lemma cut_reuse_iff h ys i j :
    cut_reuse h ys i j = true ↔
      sequence_class h = tpl ∧ i ≤ 0 ∧ (length ys ≤ j ∨ ys = []).
  Proof.
    rewrite /cut_reuse /cut_upper /cut_lower !andb_true_iff !bool_decide_eq_true.
    split.
    - intros [[Hi Hj] Ht]. split; first done. split; first lia.
      destruct ys; [by right | left; rewrite length_cons in Hj |- *; lia].
    - intros (Ht & Hi & Hspan). split; last done.
      destruct Hspan as [Hj | ->]; split; simpl in *; lia.
  Qed.

  Variable base : slice_model state Id E.

  Definition tuple_slice_model : slice_model state Id E :=
    {| Slices.arrays := storage_arrays effects;
       new_slice := new_slice base;
       is_slice := is_slice base;
       exact_tuple := λ w x, match exact_family effects w x with
         | Some TuplePayload => true | _ => false end;
       copy_segment := λ k x zs w out after,
          match k with
          | TuplePayload => tuple_materialized effects empty w zs out after
          | ListPayload => copy_segment base k x zs w out after
          end;
       subscript := subscript base;
       assign_slice := assign_slice base;
       prepare := prepare base;
       resize_error := resize_error base;
       cleanup := cleanup base |}.

  Lemma tuple_copied_contents w ys x after :
    tuple_materialized effects empty w ys (Returned x) after ->
    storage_contents TuplePayload after x = Some ys.
  Proof.
    destruct ys as [|z zs].
    - by intros [[= ->] [-> [Hempty _]]].
    - intros [_ ->]. apply tuple_values.
  Qed.

  (* For an exact empty tuple with negative stop, tupleslice retains
     the receiver. The API also allows obtaining the canonical empty
     tuple from an empty copy. The two paths agree by uniqueness. *)
  Lemma cut_refines_slice w x h ys i j out after :
    payloads w !! x = Some (h, Published TuplePayload ys) ->
    (exact_empty effects x w -> x = empty) ->
    cut_outcome w x h ys i j out after ->
    slice_get tuple_slice_model (PayloadSlice TuplePayload) x i j w out after.
  Proof.
    intros Hrow Hcanonical Hout. exists ys. split.
    { change (storage_contents TuplePayload w x = Some ys).
      by rewrite /storage_contents Hrow /= initialized_full. }
    have Hexact : exact_tuple tuple_slice_model w x = bool_decide (sequence_class h = tpl).
    { rewrite /tuple_slice_model /= /exact_family Hrow.
      destruct (bool_decide (sequence_class h = tpl)); done. }
    rewrite Hexact. rewrite /cut_outcome in Hout.
    destruct (bool_decide (sequence_class h = tpl) && (i <=? 0) && (length ys <=? j))%bool
      eqn:Hfull.
    - rewrite !andb_true_iff bool_decide_eq_true !Z.leb_le in Hfull.
      have Hreuse : cut_reuse h ys i j = true by apply cut_reuse_iff; naive_solver.
      by rewrite Hreuse in Hout.
    - have Hcopy : tuple_materialized effects empty w (segment ys i j) out after.
      { destruct (cut_reuse h ys i j) eqn:Hreuse; last done.
        apply cut_reuse_iff in Hreuse as (Hclass & Hi & Hstop).
        destruct Hstop as [Hj | ->].
        - exfalso. apply Bool.not_true_iff_false in Hfull. apply Hfull.
          by rewrite !andb_true_iff bool_decide_eq_true !Z.leb_le.
        - destruct Hout as [-> ->].
          have Hempty : exact_empty effects x w.
          { split.
            - by rewrite /storage_contents Hrow.
            - by rewrite /exact_family Hrow bool_decide_true. }
          rewrite -(Hcanonical Hempty). by rewrite /segment /high /low /=. }
      split; first done. destruct out; last done. exact (tuple_copied_contents _ _ _ _ Hcopy).
  Qed.
End Model.
