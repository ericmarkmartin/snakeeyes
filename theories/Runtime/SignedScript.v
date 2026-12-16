From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length Indexed
  IndexDispatch GraphTuple SequenceStorage HintExample GraphCollection GraphCollectionAPI GraphIndex
  GraphList GraphSlot GraphSigned.
Local Open Scope Z_scope.

(* A list subclass whose length callback reverses its own storage.
   Its three item methods use the supplied index as-is. In particular a
   still-negative index after adjustment is out of bounds. *)
Section Script.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Variable m : Z.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation unsupported := (report cfg TypeFault).
  Implicit Types (w after : state) (x : Id) (h : sequence_header Id)
    (xs : list Id) (v : option Id) (i : Z).

  Definition target w x :=
    match payloads (graph w) !! x with
    | Some (h,Published ListPayload xs) => Some (h,xs)
    | _ => None
    end.

  Lemma target_exact w x h xs : target w x = Some (h,xs) <-> row w x h xs.
  Proof.
    rewrite /target /row. destruct (payloads (graph w) !! x) as [[a [[|] slots|[|] ys]]|];
      split; congruence.
  Qed.

  Definition available w x :=
    match target w x with Some _ => true | None => false end.

  Definition unsupported_call {A : Type} : effect state A Id :=
    λ w out after, out = Raised unsupported /\ after = w.

  Definition callbacks : sequence_model state Id Id m := {|
    has_seq_length := available;
    seq_length x w out after :=
      match target w x with
      | Some (h,xs) => out = measured cfg m xs /\ after = edit w x h (rev xs)
      | None => unsupported_call w out after
      end;
    has_action _ := available;
    missing_action _ _ w e after := e = unsupported /\ after = w;
    read_item x i w out after :=
      match target w x with
      | Some (_,xs) => array_read table xs w i out after
      | None => unsupported_call w out after
      end;
    write_item v x i w out after :=
      match target w x with
      | Some (h,xs) => update cfg reserve w x h xs i v out after
      | None => unsupported_call w out after
      end
  |}.

  Definition model := GraphSigned.model cfg reserve m callbacks.
  Definition subclass w x h xs :=
    row w x h xs /\ sequence_class h <> family_class (operations cfg) ListPayload.

  Lemma unrecognized w x h xs :
    subclass w x h xs -> view cfg w x = None /\ family cfg w x = None.
  Proof.
    intros [Hrow Hneq]. rewrite -(view_kind cfg) /view Hrow bool_decide_false //.
  Qed.

  Lemma subclass_edit w x h xs ys :
    subclass w x h xs -> subclass (edit w x h ys) x h ys.
  Proof. intros [_ Hneq]. split; [apply GraphList.changed|done]. Qed.

  Local Notation call := (sequence_call (seq_length model) (has_seq_length model)
    (has_action model) (missing_action model)).

  Lemma negative {A : Type} (invoke : Id -> Z -> effect state A Id)
      op w x h xs i out after :
    subclass w x h xs -> i < 0 ->
    call invoke op x w i out after <->
      match measured cfg m xs with
      | Returned n => invoke x (i + length_Z n) (edit w x h (rev xs)) out after
      | Raised e => out = Raised e /\ after = edit w x h (rev xs)
      end.
  Proof.
    intros Hsub Hi. destruct (unrecognized _ _ _ _ Hsub) as [Hview Hkind].
    have Htarget := proj2 (target_exact _ _ _ _) (proj1 Hsub).
    rewrite (index_exact model) /dispatch_index /index_path.
    cbn [model GraphSigned.model has_action has_seq_length].
    rewrite Hkind. cbn [callbacks has_action has_seq_length].
    rewrite /available Htarget (proj2 (Z.ltb_lt _ _) Hi). cbn [andb index_body].
    rewrite /chain. cbn [model GraphSigned.model seq_length]. rewrite Hview.
    cbn [callbacks seq_length]. rewrite Htarget. split.
    - by intros (r & mid & [-> ->] & Hrun).
    - intros Hrun. by exists (measured cfg m xs),(edit w x h (rev xs)).
  Qed.

  Lemma negative_read w x h xs i :
    subclass w x h xs -> i < 0 -> Z.of_nat (length xs) <= m ->
    effect_at (λ before, sequence_read model x before i) w
      (tuple_answer (index_id reserve) (at_index (rev xs) (i + Z.of_nat (length xs))))
      (edit w x h (rev xs)).
  Proof.
    intros Hsub Hi Hsize out after.
    have Hnext := subclass_edit _ _ _ _ (rev xs) Hsub.
    have Hview := proj1 (unrecognized _ _ _ _ Hnext).
    have Htarget := proj2 (target_exact _ _ _ _) (proj1 Hnext).
    destruct (count_fits cfg m xs Hsize) as (n & Hn & Hlen).
    rewrite /sequence_read (negative _ _ _ _ _ _ _ _ _ Hsub Hi) Hn Hlen.
    cbn [model GraphSigned.model read_item]. rewrite Hview.
    cbn [callbacks read_item]. rewrite Htarget. exact (read_exact cfg reserve _ _ _ _ _).
  Qed.

  Lemma negative_write w x h xs i v out after :
    subclass w x h xs -> i < 0 -> Z.of_nat (length xs) <= m ->
    sequence_write model v x w i out after <->
      update cfg reserve (edit w x h (rev xs)) x h (rev xs)
        (i + Z.of_nat (length xs)) v out after.
  Proof.
    intros Hsub Hi Hsize.
    have Hnext := subclass_edit _ _ _ _ (rev xs) Hsub.
    have Hview := proj1 (unrecognized _ _ _ _ Hnext).
    have Htarget := proj2 (target_exact _ _ _ _) (proj1 Hnext).
    destruct (count_fits cfg m xs Hsize) as (n & Hn & Hlen).
    rewrite /sequence_write (negative _ _ _ _ _ _ _ _ _ Hsub Hi) Hn Hlen.
    cbn [model GraphSigned.model write_item]. rewrite Hview.
    cbn [callbacks write_item]. by rewrite Htarget.
  Qed.

  Lemma negative_overflow {A : Type} (invoke : Id -> Z -> effect state A Id)
      op w x h xs i :
    subclass w x h xs -> i < 0 -> m < Z.of_nat (length xs) ->
    effect_at (λ before, call invoke op x before i) w
      (Raised (report cfg Overflow)) (edit w x h (rev xs)).
  Proof.
    intros Hsub Hi Hsize out after.
    by rewrite (negative _ _ _ _ _ _ _ _ _ Hsub Hi) (count_overflow cfg m xs Hsize).
  Qed.
End Script.
