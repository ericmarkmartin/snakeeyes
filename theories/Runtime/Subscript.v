From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base tactics.
From SnakeEyes.Runtime Require Import Result Effects Lookup Indexed Mutation.

Inductive subscription_type := PlainObject | ClassObject | TypeObject.
Inductive subscription_fault := BadIndex | NotSubscriptable | NoClassMethod.
Inductive subscription_route :=
| MappingRead
| SequenceRead
| CreateAlias
| ClassRead
| ReadFailure (fault : subscription_fault).
Inductive update_route := MappingUpdate | SequenceUpdate | BadUpdateIndex | UnsupportedUpdate.

Record subscript_model (W O E : Type) (m : Z) := SubscriptModel {
  indexed_items : sequence_model W O E m;
  can_subscript : W -> O -> bool;
  can_update : W -> O -> bool;
  has_sequence_table : W -> O -> bool;
  is_index : W -> O -> bool;
  extract_index : O -> effect W Z E;
  read_mapping : O -> O -> effect W O E;
  update_mapping : option O -> O -> O -> effect W unit E;
  type_category : W -> O -> subscription_type;
  generic_alias : O -> O -> effect W O E;
  class_getitem : O -> effect W (option O) E;
  disabled_getitem : O -> bool;
  apply_class_method : O -> O -> effect W O E;
  drop_class_method : O -> option E -> W -> W -> Prop;
  subscript_error : subscription_fault -> O -> O -> W -> E -> W -> Prop
}.
Arguments indexed_items {W O E m} _.
Arguments can_subscript {W O E m} _.
Arguments can_update {W O E m} _.
Arguments has_sequence_table {W O E m} _.
Arguments is_index {W O E m} _.
Arguments extract_index {W O E m} _.
Arguments read_mapping {W O E m} _.
Arguments update_mapping {W O E m} _.
Arguments type_category {W O E m} _.
Arguments generic_alias {W O E m} _.
Arguments class_getitem {W O E m} _.
Arguments disabled_getitem {W O E m} _.
Arguments apply_class_method {W O E m} _.
Arguments drop_class_method {W O E m} _.
Arguments subscript_error {W O E m} _.

Section Read.
  Context {W O E : Type} {m : Z}.
  Variable model : subscript_model W O E m.
  Local Notation items := (indexed_items model).
  Local Notation drop := (drop_class_method model).
  Local Notation fail reason x key := (reject (subscript_error model reason x key)).

  Definition subscription_path x key w :=
    if can_subscript model w x then MappingRead
    else if has_action items Fetch w x then
      if is_index model w key then SequenceRead else ReadFailure BadIndex
    else match type_category model w x with
      | TypeObject => CreateAlias
      | ClassObject => ClassRead
      | PlainObject => ReadFailure NotSubscriptable
      end.

  Definition class_resolution x key (found : option O) : effect W O E :=
    match found with
    | None => fail NoClassMethod x key
    | Some obj =>
        if disabled_getitem model obj then λ w out after, exists mid,
          drop obj None w mid /\ fail NoClassMethod x key mid out after
        else cleanup drop obj (apply_class_method model obj key)
    end.

  Definition read_path path x key : effect W O E :=
    match path with
    | MappingRead => read_mapping model x key
    | SequenceRead => chain (extract_index model key) (λ i w, sequence_read items x w i)
    | CreateAlias => generic_alias model x key
    | ClassRead => chain (class_getitem model x) (class_resolution x key)
    | ReadFailure why => fail why x key
    end.

  Definition subscript x key : effect W O E := λ w, read_path (subscription_path x key w) x key w.

  (* Preserve the direct route for exact dictionaries. Attribute
     access, exception classification and reporting come from base. *)
  Definition subscript_lookups (base : lookup_model W O E) : lookup_model W O E := {|
    get := λ kind, match kind with Attribute => get base Attribute | Item => subscript end;
    direct_lookup := direct_lookup base;
    is_missing := is_missing base;
    clear_missing := clear_missing base;
    discard_value := discard_value base;
    report := report base
  |}.

  Lemma mapping_first x key w :
    can_subscript model w x = true -> subscript x key w = read_mapping model x key w.
  Proof. intros Hmap. by rewrite /subscript /subscription_path Hmap. Qed.

  Lemma read_by_index x key w value after :
    can_subscript model w x = false -> has_action items Fetch w x = true ->
    is_index model w key = true ->
    subscript x key w (Returned value) after <->
      exists i mid, extract_index model key w (Returned i) mid /\
        sequence_read items x mid i (Returned value) after.
  Proof.
    intros Hmap Hseq Hindex.
    by rewrite /subscript /subscription_path Hmap Hseq Hindex /read_path chain_returned.
  Qed.

  Lemma class_method_result x key w value after :
    subscription_path x key w = ClassRead ->
    subscript x key w (Returned value) after <->
      exists method mid next, class_getitem model x w (Returned (Some method)) mid /\
        disabled_getitem model method = false /\
        apply_class_method model method key mid (Returned value) next /\ drop method None next after.
  Proof.
    intros Hroute. rewrite /subscript Hroute /read_path chain_returned. split.
    - intros ([obj|] & mid & Hlookup & Hcall); last by destruct Hcall as (e & Hbad & _).
      rewrite /class_resolution in Hcall. destruct (disabled_getitem model obj) eqn:Henabled.
      + destruct Hcall as (u & _ & e & He & _). discriminate.
      + destruct Hcall as (next & Hrun & Hdrop). by exists obj, mid, next.
    - intros (obj & mid & next & Hlookup & Henabled & Hcall & Hdrop).
      exists (Some obj), mid. split; first done. rewrite /class_resolution Henabled. by exists next.
  Qed.

  Definition class_lookup_from (base : lookup_model W O E) name x : effect W (option O) E :=
    optional_lookup base Attribute x name.
End Read.

Section Update.
  Context {W O E : Type} {m : Z}.
  Variable model : subscript_model W O E m.
  Variable base : write_model W O E.
  Local Notation items := (indexed_items model).
  Local Notation indexed := (has_sequence_table model).
  Local Notation mapping := (can_update model).

  Definition update_kind (value : option O) := match value with Some _ => Assign | None => Delete end.

  (* A sequence table can be present with no assignment handler.
     Even in this case the API converts an indexable key before
     rechecking the slot. Conversion can install an assignment method. *)
  Definition index_update_path value x key w :=
    if is_index model w key then SequenceUpdate
    else if has_action items (update_kind value) w x then BadUpdateIndex
    else UnsupportedUpdate.
  Definition update_path value x key w :=
    if mapping w x then MappingUpdate
    else if indexed w x then index_update_path value x key w else UnsupportedUpdate.

  Definition update_at path value x key : effect W unit E :=
    match path with
    | MappingUpdate => update_mapping model value x key
    | SequenceUpdate => chain (extract_index model key) (λ i w, sequence_write items value x w i)
    | BadUpdateIndex => reject (subscript_error model BadIndex x key)
    | UnsupportedUpdate => λ w out after, write_effect base NoWrite x key value w out after /\
        match out with Returned _ => False | Raised _ => True end
    end.
  Definition update_item value x key : effect W unit E :=
    λ w, update_at (update_path value x key w) value x key w.

  Definition subscript_writes : write_model W O E := {|
    is_unicode := is_unicode base;
    is_dictionary := is_dictionary base;
    write_slots := λ w x op, match op with
      | SetAttribute => write_slots base w x SetAttribute
      | AssignSubscript => mapping w x
      | AssignIndex => indexed w x
      end;
    write_effect := λ route x key value w, match route with
      | MappingSlot => update_mapping model value x key w
      | SequenceSlot => update_at (index_update_path value x key w) value x key w
      | _ => write_effect base route x key value w
      end
  |}.

  Lemma update_item_exact value x key w out after :
    write_call subscript_writes ItemWrite x key value w out after <->
    update_item value x key w out after.
  Proof.
    rewrite /write_call /select_write /update_item /update_path /subscript_writes /=.
    destruct (mapping w x), (indexed w x), out; simpl; naive_solver.
  Qed.

  Lemma update_mapping_first value x key w :
    mapping w x = true -> update_item value x key w = update_mapping model value x key w.
  Proof. intros Hmapping. by rewrite /update_item /update_path Hmapping. Qed.

  Lemma update_by_index value x key w :
    mapping w x = false -> indexed w x = true -> is_index model w key = true ->
    update_item value x key w =
      chain (extract_index model key) (λ i first, sequence_write items value x first i) w.
  Proof.
    intros Hmap Hseq Hindex. by rewrite /update_item /update_path /index_update_path Hmap Hseq Hindex.
  Qed.

  Lemma preserve_other_writes kind x key value w :
    kind ≠ ItemWrite -> write_call subscript_writes kind x key value w =
      write_call base kind x key value w.
  Proof.
    destruct kind; try done. rewrite /write_call /select_write /subscript_writes /=.
    by destruct (write_slots base w x SetAttribute).
  Qed.
End Update.
