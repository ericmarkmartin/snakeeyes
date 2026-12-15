From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Objects Indexed Mutation Construction.

(* A logical table distinguishes sequence payloads from other references
   a subclass may carry. It records holes, which have no graph target.
   A complete tuple also has the ordinary TupleItems view of Objects.v. *)
Record sequence_header (Id : Type) := SequenceHeader {
  sequence_class : Id;
  sequence_attributes : gmap (list Z) Id;
  sequence_extras : list Id
}.
Arguments SequenceHeader {Id} _ _ _.
Arguments sequence_class {Id} _.
Arguments sequence_attributes {Id} _.
Arguments sequence_extras {Id} _.

Inductive sequence_phase (Id : Type) :=
| PrivateSlots (family : array_kind) (slots : list (option Id))
| Published (family : array_kind) (items : list Id).
Arguments PrivateSlots {Id} _ _.
Arguments Published {Id} _ _.

Definition sequence_entry Id := (sequence_header Id * sequence_phase Id)%type.

Section Payload.
  Context {Id : Type}.
  Implicit Types (slots : list (option Id)) (items : list Id)
                 (header : sequence_header Id) (phase : sequence_phase Id).

  Definition phase_kind phase :=
    match phase with PrivateSlots k _ | Published k _ => k end.
  Definition phase_slots phase :=
    match phase with PrivateSlots _ slots => slots | Published _ items => Some <$> items end.

  Fixpoint initialized slots : option (list Id) :=
    match slots with
    | [] => Some []
    | None :: _ => None
    | Some x :: rest => cons x <$> initialized rest
    end.

  Fixpoint occupied slots : list Id :=
    match slots with
    | [] => []
    | None :: rest => occupied rest
    | Some x :: rest => x :: occupied rest
    end.

  Lemma initialized_full items : initialized (Some <$> items) = Some items.
  Proof. induction items as [|x items IH]; simpl; [done|by rewrite IH]. Qed.

  Lemma initialized_exact slots items :
    initialized slots = Some items <-> slots = Some <$> items.
  Proof.
    split; last by intros ->; apply initialized_full.
    revert items. induction slots as [|[x|] rest IH]; intros items; simpl; try discriminate.
    - by intros [= <-].
    - destruct (initialized rest) as [xs|] eqn:Hrest; last discriminate.
      intros [= <-]. simpl. by rewrite (IH xs eq_refl).
  Qed.

  Lemma occupied_member slots y : y ∈ occupied slots <-> Some y ∈ slots.
  Proof.
    induction slots as [|[x|] rest IH]; simpl; first by rewrite !elem_of_nil.
    - rewrite !elem_of_cons IH. naive_solver.
    - rewrite elem_of_cons IH. naive_solver.
  Qed.

  Lemma occupied_full items : occupied (Some <$> items) = items.
  Proof. induction items as [|x items IH]; simpl; [done|by rewrite IH]. Qed.

  (* Publication consumes the private view. Subsequent structural
     changes are available only to a published list. *)
  Inductive sequence_step : sequence_phase Id -> sequence_phase Id -> Prop :=
  | WriteSlot family slots n old value :
      at_index slots n = Some old ->
      sequence_step (PrivateSlots family slots)
                    (PrivateSlots family (replace_at slots n (Some value)))
  | FillVacant family items :
      sequence_step (PrivateSlots family (vacant (Z.of_nat (length items))))
                    (PrivateSlots family (Some <$> items))
  | Publish family items :
      sequence_step (PrivateSlots family (Some <$> items)) (Published family items)
  | ModifyList before after :
      sequence_step (Published ListPayload before) (Published ListPayload after).

  Lemma published_tuple_frozen items phase :
    ~ sequence_step (Published TuplePayload items) phase.
  Proof. intros Hstep. inversion Hstep. Qed.

  Lemma cannot_unpublish family items other slots :
    ~ sequence_step (Published family items) (PrivateSlots other slots).
  Proof. intros Hstep. inversion Hstep. Qed.

  Definition header_record header :=
    ObjectRecord (sequence_class header) Ordinary (sequence_attributes header) (sequence_extras header).

  Definition sequence_record header phase :=
    let slots := phase_slots phase in
    let c := sequence_class header in
    let attrs := sequence_attributes header in
    let extra := sequence_extras header in
    match phase_kind phase, initialized slots with
    | TuplePayload, Some items => ObjectRecord c (TupleItems items) attrs extra
    | _, _ => ObjectRecord c Ordinary attrs (occupied slots ++ extra)
    end.

  Lemma sequence_class_edge header phase y :
    class_edge (sequence_record header phase) y <-> sequence_class header = y.
  Proof.
    rewrite /sequence_record. destruct (phase_kind phase), (initialized (phase_slots phase));
      rewrite /class_edge /=; tauto.
  Qed.

  Lemma never_class header phase bases :
    kind (sequence_record header phase) <> ClassBases bases.
  Proof.
    rewrite /sequence_record. destruct (phase_kind phase), (initialized (phase_slots phase)); discriminate.
  Qed.

  Lemma sequence_edge header phase y :
    strong_edge (sequence_record header phase) y <->
      strong_edge (header_record header) y \/ Some y ∈ phase_slots phase.
  Proof.
    rewrite /sequence_record /strong_edge /class_edge /header_record.
    destruct (phase_kind phase), (initialized (phase_slots phase)) as [items|] eqn:Hitems;
      simpl; try by rewrite elem_of_app occupied_member; tauto.
    apply initialized_exact in Hitems. rewrite Hitems -occupied_member occupied_full. tauto.
  Qed.

  Lemma published_tuple header items :
    kind (sequence_record header (Published TuplePayload items)) = TupleItems items.
  Proof. by rewrite /sequence_record /= initialized_full. Qed.

  Lemma initialized_record header family items :
    sequence_record header (PrivateSlots family (Some <$> items)) =
    sequence_record header (Published family items).
  Proof. done. Qed.

  Lemma index_member items n value :
    at_index items n = Some value -> value ∈ items.
  Proof.
    rewrite /at_index. destruct (n <? 0)%Z; first discriminate.
    intros Hi. apply list_elem_of_In. eapply nth_error_In; eassumption.
  Qed.

  Lemma full_slot_member items y : Some y ∈ (Some <$> items) <-> y ∈ items.
  Proof. by rewrite -occupied_member occupied_full. Qed.
End Payload.

Section Items.
  Context {X : Type}.
  Implicit Types (items : list X) (n : Z) (x y : X).

  Lemma replace_at_length items n x y :
    at_index items n = Some y ->
    length (replace_at items n x) = length items.
  Proof.
    rewrite /at_index /replace_at. destruct (n <? 0)%Z; first discriminate.
    intros Hi. have Hlt : (Z.to_nat n < length items)%nat by apply nth_error_Some; congruence.
    rewrite length_app length_firstn /= length_skipn. lia.
  Qed.

  Lemma replace_at_member items n x y :
    y ∈ replace_at items n x -> y = x \/ y ∈ items.
  Proof.
    rewrite /replace_at elem_of_app elem_of_cons.
    intros [Hbefore | [-> | Hafter]]; [right | by left | right].
    - rewrite -(firstn_skipn (Z.to_nat n) items) elem_of_app. auto.
    - rewrite -(firstn_skipn (S (Z.to_nat n)) items) elem_of_app. auto.
  Qed.

  Lemma insert_at_end items x :
    insert_at items (Z.of_nat (length items)) x = items ++ [x].
  Proof.
    rewrite /insert_at /insertion_offset.
    have Hnonneg : (Z.of_nat (length items) <? 0)%Z = false by apply Z.ltb_ge; lia.
    by rewrite Hnonneg Z.min_id Nat2Z.id firstn_all skipn_all.
  Qed.

  Lemma insert_at_member items n x y :
    y ∈ insert_at items n x -> y = x \/ y ∈ items.
  Proof.
    rewrite /insert_at elem_of_app elem_of_cons.
    set (i := insertion_offset items n). intros H.
    rewrite -(firstn_skipn i items) elem_of_app. tauto.
  Qed.
End Items.

Record sequence_world (Id : Type) `{Countable Id} := SequenceWorld {
  sequence_heap : object_heap Id;
  payloads : gmap Id (sequence_entry Id)
}.
Arguments sequence_world _ {_ _}.
Arguments SequenceWorld {Id _ _} _ _.
Arguments sequence_heap {Id _ _} _.
Arguments payloads {Id _ _} _.

Section Storage.
  Context `{Countable Id}.
  Implicit Types (w : sequence_world Id) (x : Id) (header : sequence_header Id)
                 (phase : sequence_phase Id) (items : list Id) (slots : list (option Id)).

  Definition consistent w :=
    forall x header phase, payloads w !! x = Some (header, phase) ->
      object_at (sequence_heap w) x (sequence_record header phase).

  Definition put_payload w x header phase :=
    SequenceWorld (<[x := Some (sequence_record header phase)]> (sequence_heap w))
                  (<[x := (header, phase)]> (payloads w)).

  Definition slots_live w slots :=
    forall y, Some y ∈ slots -> live (sequence_heap w) y.

  Definition items_live w items :=
    forall y, y ∈ items -> live (sequence_heap w) y.

  Lemma full_slots_live w items : slots_live w (Some <$> items) <-> items_live w items.
  Proof. rewrite /slots_live /items_live. setoid_rewrite full_slot_member. done. Qed.

  Lemma stored_slots_live w x header phase :
    heap_closed (sequence_heap w) ->
    object_at (sequence_heap w) x (sequence_record header phase) ->
    slots_live w (phase_slots phase).
  Proof.
    intros Hclosed Hx y Hy. apply (proj1 (Hclosed _ _ Hx)).
    by apply sequence_edge; right.
  Qed.

  Lemma published_items_live w x header family items :
    heap_closed (sequence_heap w) ->
    object_at (sequence_heap w) x (sequence_record header (Published family items)) ->
    items_live w items.
  Proof.
    intros Hclosed Hx. apply full_slots_live.
    exact (stored_slots_live _ _ _ _ Hclosed Hx).
  Qed.

  Lemma updated_slots_live w slots n value :
    slots_live w slots -> live (sequence_heap w) value ->
    slots_live w (replace_at slots n (Some value)).
  Proof.
    intros Hslots Hvalue y Hy. apply replace_at_member in Hy as [[= ->]|Hy]; auto.
  Qed.

  Lemma replacement_live w items n value :
    items_live w items -> live (sequence_heap w) value ->
    items_live w (replace_at items n value).
  Proof.
    intros Hitems Hvalue y Hy. apply replace_at_member in Hy as [->|Hy]; auto.
  Qed.

  Lemma insertion_live w items n value :
    items_live w items -> live (sequence_heap w) value ->
    items_live w (insert_at items n value).
  Proof.
    intros Hitems Hvalue y Hy. apply insert_at_member in Hy as [->|Hy]; auto.
  Qed.

  Lemma reverse_live w items : items_live w items -> items_live w (rev items).
  Proof. intros Hitems y Hy. apply Hitems. rewrite list_elem_of_In in Hy. by rewrite list_elem_of_In in_rev. Qed.

  Lemma put_consistent w x header phase :
    consistent w -> consistent (put_payload w x header phase).
  Proof.
    intros Hstore y hdr p. rewrite /put_payload /object_at /=.
    destruct (decide (x = y)) as [->|Hne].
    - rewrite !lookup_insert_eq. by intros [= <- <-].
    - rewrite !lookup_insert_ne //. apply Hstore.
  Qed.

  Lemma publish_same_heap w x header family items :
    consistent w -> payloads w !! x = Some (header, PrivateSlots family (Some <$> items)) ->
    sequence_heap (put_payload w x header (Published family items)) = sequence_heap w.
  Proof.
    intros Hstore Hx. simpl. unfold object_heap. apply insert_id. exact (Hstore _ _ _ Hx).
  Qed.

  Lemma change_payload_closed w x header before phase :
    heap_closed (sequence_heap w) ->
    object_at (sequence_heap w) x (sequence_record header before) ->
    slots_live w (phase_slots phase) ->
    heap_closed (sequence_heap (put_payload w x header phase)).
  Proof.
    intros Hclosed Hx Hitems.
    assert (Hclasses : forall y, is_class (sequence_heap w) y ->
      is_class (sequence_heap (put_payload w x header phase)) y).
    { intros y (c & bases & Hy & Hb). destruct (decide (x = y)) as [->|Hne].
      - unfold object_at in *. assert (c = sequence_record header before) by congruence.
        subst c. exfalso. eapply never_class; eassumption.
      - exists c, bases. split; last done. by rewrite /object_at /= lookup_insert_ne. }
    intros y d Hy. eapply record_valid_mono; [apply live_insert | exact Hclasses |].
    rewrite /object_at /= in Hy. destruct (decide (x = y)) as [->|Hne].
    - rewrite lookup_insert_eq in Hy. inversion Hy; subst d.
      destruct (Hclosed _ _ Hx) as [Hedges Htype]. split; intros z Hz.
      + apply sequence_edge in Hz as [Hbase | Hslot].
        * apply Hedges. by apply sequence_edge; left.
        * by apply Hitems.
      + apply Htype, sequence_class_edge. by apply sequence_class_edge in Hz.
    - rewrite lookup_insert_ne // in Hy. exact (Hclosed _ _ Hy).
  Qed.
End Storage.

(* These effects remain implementation-specific. In particular dropping a
   displaced reference may change the sequence a second time. *)
Record sequence_effects (Id E : Type) `{Countable Id} := SequenceEffects {
  family_class : array_kind -> Id;
  on_index_error : index_error -> sequence_world Id -> E -> sequence_world Id -> Prop;
  on_build_error : build_failure -> sequence_world Id -> E -> sequence_world Id -> Prop;
  on_item_release : Id -> sequence_world Id -> sequence_world Id -> Prop;
  tuple_is_shared : sequence_world Id -> Id -> Prop
}.
Arguments sequence_effects _ _ {_ _}.
Arguments family_class {Id E _ _} _.
Arguments on_index_error {Id E _ _} _.
Arguments on_build_error {Id E _ _} _.
Arguments on_item_release {Id E _ _} _.
Arguments tuple_is_shared {Id E _ _} _.

Section Operations.
  Context `{Countable Id} {E : Type}.
  Variable effects : sequence_effects Id E.
  Implicit Types (w : sequence_world Id) (x : Id) (header : sequence_header Id)
                 (items : list Id) (slots : list (option Id)) (family : array_kind).

  Definition storage_contents family w x :=
    match payloads w !! x with
    | None => None
    | Some (_, phase) =>
        match family, phase_kind phase with
        | ListPayload, ListPayload | TuplePayload, TuplePayload => initialized (phase_slots phase)
        | _, _ => None
        end
    end.

  Definition commit_items x items w after :=
    exists header previous, payloads w !! x = Some (header, Published ListPayload previous) /\
      items_live w items /\ after = put_payload w x header (Published ListPayload items).

  Definition storage_arrays : array_model (sequence_world Id) Id E :=
    {| contents := storage_contents; index_failure := on_index_error effects;
       release_item := on_item_release effects; commit_list := commit_items |}.

  Definition fresh_header family := SequenceHeader (family_class effects family) ∅ [].

  Definition begin_build family n w x after :=
    sequence_heap w !! x = None /\ is_class (sequence_heap w) (family_class effects family) /\
    after = put_payload w x (fresh_header family) (PrivateSlots family (vacant n)).

  Definition install_slots family x slots w after :=
    exists header previous, payloads w !! x = Some (header, PrivateSlots family previous) /\
      length slots = length previous /\ slots_live w slots /\
      after = put_payload w x header (PrivateSlots family slots).

  Definition storage_construction : construction_model (sequence_world Id) Id E :=
    {| arrays := storage_arrays; allocate := begin_build; build_error := on_build_error effects;
       install := install_slots; tuple_shared := tuple_is_shared effects |}.

  Lemma fresh_record_valid (h : object_heap Id) family n :
    is_class h (family_class effects family) ->
    record_valid h (sequence_record (fresh_header family) (PrivateSlots family (vacant n))).
  Proof.
    intros Hclass. split; intros y Hy.
    - apply sequence_edge in Hy as [Hbase | Hslot].
      + destruct Hbase as [[<-|[]]|[(key & Hkey)|[Hextra|[]]]].
        * by apply live_class.
        * by rewrite /= lookup_empty in Hkey.
        * by inversion Hextra.
      + simpl in Hslot. apply list_elem_of_In, repeat_spec in Hslot. discriminate.
    - apply sequence_class_edge in Hy. by subst y.
  Qed.

  Lemma public_contents w x header family items :
    payloads w !! x = Some (header, Published family items) ->
    contents storage_arrays family w x = Some items.
  Proof.
    intros Hx. rewrite /storage_arrays /storage_contents /= Hx /= initialized_full.
    by destruct family.
  Qed.

  Lemma ready_contents w x header family items :
    payloads w !! x = Some (header, PrivateSlots family (Some <$> items)) ->
    contents storage_arrays family w x = Some items.
  Proof.
    intros Hx. rewrite /storage_arrays /storage_contents /= Hx /= initialized_full.
    by destruct family.
  Qed.

  Lemma hole_blocks_contents w x header family slots n :
    payloads w !! x = Some (header, PrivateSlots family slots) ->
    at_index slots n = Some None -> contents storage_arrays family w x = None.
  Proof.
    intros Hx Hhole. rewrite /storage_arrays /storage_contents /= Hx /=.
    destruct (initialized slots) as [items|] eqn:Hready; last by destruct family.
    apply initialized_exact in Hready. subst slots. exfalso.
    exact (initialized_no_holes items n Hhole).
  Qed.

  Lemma commit_published w x header items updated :
    payloads w !! x = Some (header, Published ListPayload items) ->
    items_live w updated ->
    committed storage_arrays x w updated (put_payload w x header (Published ListPayload updated)).
  Proof.
    intros Hx Hlive. split.
    - exists header, items. done.
    - eapply public_contents. simpl. by rewrite lookup_insert_eq.
  Qed.

  Lemma replacement_committed w x header items n old value :
    payloads w !! x = Some (header, Published ListPayload items) ->
    at_index items n = Some old -> items_live w (replace_at items n value) ->
    let mid := put_payload w x header (Published ListPayload (replace_at items n value)) in
    contents storage_arrays ListPayload mid x = Some (replace_at items n value) /\
    at_index (replace_at items n value) n = Some value /\
    forall after, on_item_release effects old mid after ->
      list_replace storage_arrays x items w n value (Returned tt) after.
  Proof.
    intros Hx Hindex Hitems mid.
    have Hcommit := commit_published _ _ _ _ _ Hx Hitems.
    split; first exact (proj2 Hcommit). split; first by eapply replacement_visible.
    intros after Hrelease. eapply Replaced; eassumption.
  Qed.

  Lemma install_before_release w x header family slots n old value :
    payloads w !! x = Some (header, PrivateSlots family slots) ->
    at_index slots n = Some old -> slots_live w (replace_at slots n (Some value)) ->
    let written := replace_at slots n (Some value) in
    let mid := put_payload w x header (PrivateSlots family written) in
    forall after, drop_previous storage_construction old mid after ->
      fill storage_construction family x slots n value w written (Returned tt) after.
  Proof.
    intros Hx Hslot Hlive written mid after Hdrop. eapply Filled; [exact Hslot| |exact Hdrop].
    exists header, slots. split; first done. split; first by eapply replace_at_length.
    done.
  Qed.

  Lemma initialized_slot w x header family slots n value :
    payloads w !! x = Some (header, PrivateSlots family slots) ->
    at_index slots n = Some None -> slots_live w (replace_at slots n (Some value)) ->
    let written := replace_at slots n (Some value) in
    fill storage_construction family x slots n value w written (Returned tt)
      (put_payload w x header (PrivateSlots family written)).
  Proof.
    intros Hx Hslot Hlive written.
    exact (install_before_release _ _ _ _ _ _ _ _ Hx Hslot Hlive _ eq_refl).
  Qed.

  Lemma reverse_committed sort_effect w x header items :
    payloads w !! x = Some (header, Published ListPayload items) ->
    items_live w (rev items) ->
    order_call storage_arrays sort_effect ReverseList x items w (Returned tt)
      (put_payload w x header (Published ListPayload (rev items))).
  Proof. intros Hx Hitems. apply Reversed; first done. eapply commit_published; eassumption. Qed.

  Lemma insert_committed w x header items n value :
    payloads w !! x = Some (header, Published ListPayload items) ->
    items_live w (insert_at items n value) ->
    array_insert storage_arrays x items w n value (Returned tt)
      (put_payload w x header (Published ListPayload (insert_at items n value))).
  Proof. intros Hx Hitems. apply Inserted. eapply commit_published; eassumption. Qed.
End Operations.
