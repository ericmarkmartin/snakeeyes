From Stdlib Require Import ZArith List Lia.
From SnakeEyes.Runtime Require Import Result Length.
Import ListNotations.
Local Open Scope Z_scope.

Inductive array_kind := ListPayload | TuplePayload.
Inductive index_error := OutOfBounds | ResizeFailed.

Definition at_index {O} (items : list O) (n : Z) : option O :=
  if n <? 0 then None else nth_error items (Z.to_nat n).

Definition replace_at {O} (items : list O) (n : Z) (value : O) :=
  firstn (Z.to_nat n) items ++ value :: skipn (S (Z.to_nat n)) items.

(* PyList_Insert clips to [0, length] after one negative-index adjustment. *)
Definition insertion_offset {O} (items : list O) (n : Z) :=
  let size := Z.of_nat (length items) in
  Z.to_nat (if n <? 0 then Z.max 0 (n + size) else Z.min size n).

Definition insert_at {O} (items : list O) (n : Z) (value : O) :=
  let i := insertion_offset items n in firstn i items ++ value :: skipn i items.

Lemma replacement_visible {O} (items : list O) n old value :
  at_index items n = Some old -> at_index (replace_at items n value) n = Some value.
Proof.
  unfold at_index, replace_at. destruct (n <? 0); [discriminate|].
  intros H. assert (Z.to_nat n < length items)%nat by (apply nth_error_Some; congruence).
  rewrite nth_error_app2; rewrite length_firstn, Nat.min_l by lia.
  - rewrite Nat.sub_diag. reflexivity.
  - lia.
Qed.

Record array_model (World Object Exception : Type) := {
  contents : array_kind -> World -> Object -> option (list Object);
  index_failure : index_error -> World -> Exception -> World -> Prop;
  release_item : Object -> World -> World -> Prop;
  (* Commit includes the update to the container's owned references. *)
  commit_list : Object -> list Object -> World -> World -> Prop
}.

Arguments contents {World Object Exception} _.
Arguments index_failure {World Object Exception} _.
Arguments release_item {World Object Exception} _.
Arguments commit_list {World Object Exception} _.

Section Arrays.
  Context {World Object Exception : Type}.
  Variable model : array_model World Object Exception.
  Variable obj : Object.
  Variable items : list Object.
  Variable w : World.
  Variable n : Z.

  Inductive array_read : api_result Object Exception -> World -> Prop :=
  | ReadHit item : at_index items n = Some item -> array_read (Returned item) w
  | ReadMiss e after : at_index items n = None ->
      index_failure model OutOfBounds w e after -> array_read (Raised e) after.

  Definition committed updated mid :=
    commit_list model obj updated w mid /\ contents model ListPayload mid obj = Some updated.

  (* On success a finalizer sees the replacement already installed. On an
     invalid index the incoming reference is dropped before setting the error. *)
  Inductive list_replace (value : Object) : api_result unit Exception -> World -> Prop :=
  | Replaced old mid after : at_index items n = Some old ->
      committed (replace_at items n value) mid ->
      release_item model old mid after -> list_replace value (Returned tt) after
  | Invalid mid e after : at_index items n = None ->
      release_item model value w mid -> index_failure model OutOfBounds mid e after ->
      list_replace value (Raised e) after.

  Lemma replace_before_release value after :
    list_replace value (Returned tt) after ->
    exists old mid updated, at_index items n = Some old /\
      contents model ListPayload mid obj = Some updated /\
      at_index updated n = Some value /\ release_item model old mid after.
  Proof.
    intros H. inversion H as [old mid final Hread [_ Hwritten] Hrelease|]; subst.
    exists old, mid, (replace_at items n value). eauto 8 using replacement_visible.
  Qed.

  Inductive array_insert (value : Object) : api_result unit Exception -> World -> Prop :=
  | Inserted after : committed (insert_at items n value) after -> array_insert value (Returned tt) after
  | InsertFailed e after : index_failure model ResizeFailed w e after -> array_insert value (Raised e) after.
End Arrays.

(* Abstract sequence APIs consult the length slot only for a negative
   index, and only after establishing the requested item slot exists. *)
Inductive sequence_action := Fetch | Assign | Delete.

Section Sequence.
  Context {World Object Exception : Type} {m : Z}.
  Variable length_of : Object -> World -> api_result (length_value m) Exception -> World -> Prop.
  Variable has_length : World -> Object -> bool.

  Inductive adjust (o : Object) (w : World) (n : Z) : api_result Z Exception -> World -> Prop :=
  | Unadjusted : (0 <= n \/ has_length w o = false) -> adjust o w n (Returned n) w
  | Adjusted len after : n < 0 -> has_length w o = true ->
      length_of o w (Returned len) after -> adjust o w n (Returned (n + length_Z len)) after
  | LengthFailed e after : n < 0 -> has_length w o = true ->
      length_of o w (Raised e) after -> adjust o w n (Raised e) after.

  Variable supported : sequence_action -> World -> Object -> bool.
  Variable unsupported : sequence_action -> Object -> World -> Exception -> World -> Prop.
  Context {Value : Type}.
  Variable invoke : Object -> Z -> World -> api_result Value Exception -> World -> Prop.

  Inductive sequence_call (op : sequence_action) (o : Object) (w : World) (n : Z)
      : api_result Value Exception -> World -> Prop :=
  | NoItemSlot e after : supported op w o = false -> unsupported op o w e after ->
      sequence_call op o w n (Raised e) after
  | AdjustmentError e after : supported op w o = true ->
      adjust o w n (Raised e) after -> sequence_call op o w n (Raised e) after
  | ItemSlot index mid out after : supported op w o = true ->
      adjust o w n (Returned index) mid -> invoke o index mid out after ->
      sequence_call op o w n out after.
End Sequence.

Record sequence_model (World Object Exception : Type) (m : Z) := {
  seq_length : Object -> World -> api_result (length_value m) Exception -> World -> Prop;
  has_seq_length : World -> Object -> bool;
  has_action : sequence_action -> World -> Object -> bool;
  missing_action : sequence_action -> Object -> World -> Exception -> World -> Prop;
  read_item : Object -> Z -> World -> api_result Object Exception -> World -> Prop;
  write_item : option Object -> Object -> Z -> World -> api_result unit Exception -> World -> Prop
}.

Arguments seq_length {World Object Exception m} _.
Arguments has_seq_length {World Object Exception m} _.
Arguments has_action {World Object Exception m} _.
Arguments missing_action {World Object Exception m} _.
Arguments read_item {World Object Exception m} _.
Arguments write_item {World Object Exception m} _.

Section Operations.
  Context {World Object Exception : Type} {m : Z}.
  Variable model : sequence_model World Object Exception m.

  Definition sequence_read :=
    sequence_call (seq_length model) (has_seq_length model)
      (has_action model) (missing_action model)
      (read_item model) Fetch.

  Definition sequence_write (value : option Object) :=
    sequence_call (seq_length model) (has_seq_length model)
      (has_action model) (missing_action model)
      (write_item model value) (match value with Some _ => Assign | None => Delete end).
End Operations.
