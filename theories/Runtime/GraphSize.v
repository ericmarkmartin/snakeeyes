From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length ContainerSize
  Indexed GraphTuple SequenceStorage HintExample GraphCollection GraphCollectionAPI
  GraphIndex GraphSlot GraphSigned.
Local Open Scope Z_scope.

(* The concrete size APIs read the payload, including on subclasses.
   The protocol APIs can invoke either of two independent methods. *)
Inductive size_slot := Payload (k : array_kind) | SequenceMethod | MappingMethod.

Definition container (k : array_kind) :=
  match k with
  | ListPayload => ContainerSize.ListItems
  | TuplePayload => ContainerSize.TupleItems
  end.

Section Size.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable m : Z.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation count := (length_value m).
  Implicit Types (w after : state) (x : Id) (k : array_kind) (h : sequence_header Id)
    (xs : list Id) (protocol : length_protocol) (n : count).

  Definition size_of k w x := contents table k w x ≫= checked_count m.

  Definition sizes : container_view state Id m :=
    λ kind, match kind with
    | ContainerSize.ListItems => size_of ListPayload
    | ContainerSize.TupleItems => size_of TuplePayload
    | _ => λ _ _, None
    end.

  Lemma sizes_exact k w x xs n :
    contents table k w x = Some xs ->
    sizes (container k) w x = Some n <-> measured cfg m xs = Returned n.
  Proof.
    intros Hrow. have Hsize : sizes (container k) w x = size_of k w x by destruct k.
    rewrite Hsize.
    rewrite /size_of Hrow /= /measured.
    destruct (checked_count m xs); split; congruence.
  Qed.

  Lemma sizes_complete k w x xs :
    contents table k w x = Some xs -> Z.of_nat (length xs) <= m ->
    exists n, sizes (container k) w x = Some n /\ length_Z n = Z.of_nat (length xs).
  Proof.
    intros Hrow Hfits. destruct (count_fits cfg m xs Hfits) as (n & Hn & Hcount).
    exists n. by rewrite (sizes_exact _ _ _ _ _ Hrow).
  Qed.

  Definition unavailable (_ : length_protocol) (_ : Id) w e after :=
    e = report cfg TypeFault /\ after = w.

  Variable sq : sequence_model state Id Id m.
  Variable has_mapping : state -> Id -> bool.
  Variable mapping_count : Id -> effect state count Id.

  Definition sequence w x :=
    match family cfg w x with
    | Some k => Some (Payload k)
    | None => if has_seq_length sq w x then Some SequenceMethod else None
    end.

  Definition mapping w x :=
    match family cfg w x with
    | Some k => Some (Payload k)
    | None => if has_mapping w x then Some MappingMethod else None
    end.

  Definition lookup protocol w x := select_length protocol (sequence w x) (mapping w x).

  Definition invoke slot x : effect state count Id :=
    match slot with
    | Payload k => λ w out after, exists xs, contents table k w x = Some xs /\
        out = measured cfg m xs /\ after = w
    | SequenceMethod => seq_length sq x
    | MappingMethod => mapping_count x
    end.

  Definition size protocol := length_call m (lookup protocol) (unavailable protocol) invoke.

  Lemma exact protocol w x k :
    family cfg w x = Some k -> lookup protocol w x = Some (Payload k).
  Proof. intros Hkind. rewrite /lookup /sequence /mapping Hkind. by destruct protocol. Qed.

  Lemma known_payload protocol w x k :
    lookup protocol w x = Some (Payload k) -> exists xs, contents table k w x = Some xs.
  Proof.
    intros Hlookup. destruct (family cfg w x) as [j|] eqn:Hkind.
    - rewrite (exact protocol w x j Hkind) in Hlookup. injection Hlookup as ->.
      destruct (known cfg w x k Hkind) as (h & xs & Hview).
      exists xs. exact (proj2 (observed cfg _ _ _ _ _ Hview)).
    - rewrite /lookup /sequence /mapping Hkind in Hlookup.
      by destruct protocol, (has_seq_length sq w x), (has_mapping w x).
  Qed.

  Lemma sequence_selected protocol w x :
    lookup protocol w x = Some SequenceMethod -> has_seq_length sq w x = true.
  Proof.
    rewrite /lookup /sequence /mapping. destruct (family cfg w x); first by destruct protocol.
    by destruct protocol, (has_seq_length sq w x), (has_mapping w x).
  Qed.

  Lemma mapping_selected protocol w x :
    lookup protocol w x = Some MappingMethod -> has_mapping w x = true.
  Proof.
    rewrite /lookup /sequence /mapping. destruct (family cfg w x); first by destruct protocol.
    by destruct protocol, (has_seq_length sq w x), (has_mapping w x).
  Qed.

  Lemma selected protocol slot w x out after :
    lookup protocol w x = Some slot ->
    size protocol x w out after <-> invoke slot x w out after.
  Proof.
    intros Hslot. split; first by intros Hcall; exact (known_slot Hslot Hcall).
    intros Hcall. eapply Dispatch; eassumption.
  Qed.

  Lemma absent protocol w x :
    lookup protocol w x = None ->
    effect_at (size protocol x) w (Raised (report cfg TypeFault)) w.
  Proof.
    intros Hnone out after. split.
    - intros Hcall. destruct (missing_slot Hnone Hcall) as (e & -> & -> & ->). done.
    - intros [-> ->]. apply Dispatch.Missing; done.
  Qed.

  Lemma builtin protocol w x k h xs :
    view cfg w x = Some (k,h,xs) ->
    effect_at (size protocol x) w (measured cfg m xs) w.
  Proof.
    intros Hview out after.
    destruct (observed cfg _ _ _ _ _ Hview) as [Hkind Hrow].
    rewrite (selected _ _ _ _ _ _ (exact protocol w x k Hkind)). split.
    - intros (ys & Hy & Hout & ->). rewrite Hrow in Hy. by injection Hy as <-.
    - intros [-> ->]. by exists xs.
  Qed.

  Lemma prefer_sequence w x :
    family cfg w x = None -> has_seq_length sq w x = true ->
    lookup ObjectSize w x = Some SequenceMethod /\
      lookup SequenceSize w x = Some SequenceMethod.
  Proof. intros Hkind Hsq. by rewrite /lookup /sequence Hkind Hsq. Qed.

  Lemma mapping_only w x :
    family cfg w x = None -> has_seq_length sq w x = false -> has_mapping w x = true ->
    lookup ObjectSize w x = Some MappingMethod /\
      lookup MappingSize w x = Some MappingMethod /\ lookup SequenceSize w x = None.
  Proof. intros Hkind Hsq Hmp. by rewrite /lookup /sequence /mapping Hkind Hsq Hmp. Qed.

  (* The size selected for PySequence_Size agrees with the service
     used to adjust negative indices in all three signed item APIs. *)
  Lemma signed_size (reserve : index_reserve cfg) w x out after :
    has_seq_length (GraphSigned.model cfg reserve m sq) w x = true ->
    size SequenceSize x w out after <->
      seq_length (GraphSigned.model cfg reserve m sq) x w out after.
  Proof.
    cbn [GraphSigned.model has_seq_length seq_length].
    rewrite -(view_kind cfg w x).
    destruct (view cfg w x) as [[[k h] xs]|] eqn:Hview.
    - intros _. exact (builtin SequenceSize w x k h xs Hview out after).
    - intros Hsq. apply (selected SequenceSize SequenceMethod).
      have Hkind : family cfg w x = None by rewrite -(view_kind cfg w x) Hview.
      exact (proj2 (prefer_sequence w x Hkind Hsq)).
  Qed.
End Size.
