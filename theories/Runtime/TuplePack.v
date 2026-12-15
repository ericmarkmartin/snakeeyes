From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Indexed Construction SequenceStorage.

Record tuple_model (W Id E : Type) := TupleModel {
  construction : construction_model W Id E;
  empty_tuple : W -> Id;
  publish_tuple : Id -> W -> W -> Prop
}.
Arguments TupleModel {W Id E} _ _ _.
Arguments construction {W Id E} _.
Arguments empty_tuple {W Id E} _.
Arguments publish_tuple {W Id E} _.

Section Packing.
  Context {W Id E : Type}.
  Variable m : tuple_model W Id E.
  Local Notation build := (construction m).
  Local Notation store := (arrays build).

  (* Packing gets a reference to each argument. There is no callback
     between reading the arguments and publishing the initialized tuple. *)
  Definition pack (items : list Id) : effect W Id E :=
    λ w out after,
      match items with
      | [] => out = Returned (empty_tuple m w) /\ after = w /\
              contents store TuplePayload w (empty_tuple m w) = Some []
      | _ :: _ => exists ready, complete_build build TuplePayload items w out ready /\
          match out with
          | Returned x => publish_tuple m x ready after /\
                          contents store TuplePayload after x = Some items
          | Raised _ => after = ready
          end
      end.

  Lemma packed_contents items w x after :
    pack items w (Returned x) after ->
    contents store TuplePayload after x = Some items.
  Proof.
    destruct items; [intros ([= ->] & -> & Hitems)|intros (mid & _ & _ & Hitems)]; done.
  Qed.

  Lemma pack_failure items w e after :
    pack items w (Raised e) after ->
    items ≠ [] /\ build_error build AllocationFailed w e after.
  Proof.
    destruct items as [|x xs]; first by intros ([=] & _).
    intros (ready & (mid & Hbuild & Heq) & ->). simpl in Heq. subst ready.
    inversion Hbuild; subst; [lia|done].
  Qed.

  Lemma pack_single x w t after :
    pack [x] w (Returned t) after ->
    exists ready, singleton_build build TuplePayload x w (Returned t) ready /\
                  publish_tuple m t ready after.
  Proof. intros (ready & Hbuilt & Hpub & _). by exists ready. Qed.

  Lemma index_after_pack items w t after n y :
    pack items w (Returned t) after -> at_index items n = Some y ->
    contents store TuplePayload after t = Some items /\
    (forall out last, array_read store items after n out last ->
       out = Returned y /\ last = after).
  Proof.
    intros Hpack Hitem. split; first by eapply packed_contents.
    intros out last Hread. inversion Hread; subst; intuition congruence.
  Qed.
End Packing.

Section SequenceWorld.
  Context `{Countable Id} {E : Type}.
  Variable effects : sequence_effects Id E.
  Variable empty : Id.

  Definition publish (x : Id) (w after : sequence_world Id) :=
    exists header items,
      payloads w !! x = Some (header, PrivateSlots TuplePayload (Some <$> items)) /\
      after = put_payload w x header (Published TuplePayload items).

  Definition storage_packing :=
    TupleModel (storage_construction effects) (λ _, empty) publish.
End SequenceWorld.
