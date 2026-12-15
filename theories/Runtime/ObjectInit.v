From Stdlib Require Import ZArith Lia List.
From SnakeEyes.Runtime Require Import Result Effects TypeInfo.
Local Open Scope Z_scope.

(* Class-specific storage and target sizes. A zero item size selects a
   fixed header. The preheader and inline values are runtime bookkeeping,
   separate from the extension's payload. *)
Record instance_layout := InstanceLayout {
  basicsize : Z;
  itemsize : Z;
  preheader : Z;
  inline_bytes : Z
}.

Record target := Target {
  fixed_header : Z;
  variable_header : Z;
  alignment : Z;
  size_limit : Z
}.

Definition header t (n : option Z) :=
  match n with None => fixed_header t | Some _ => variable_header t end.

Definition shape l (n : Z) := if itemsize l =? 0 then None else Some n.
Definition extent l n := basicsize l + itemsize l * n.
Definition body t l n := padded (alignment t) (extent l (n+1)).
Definition total t l n := preheader l + body t l n + inline_bytes l.

Definition valid_layout t l :=
  0 < alignment t /\ 0 < fixed_header t <= variable_header t /\
  0 <= itemsize l /\ 0 <= preheader l /\ 0 <= inline_bytes l /\
  header t (shape l 0) <= basicsize l.

(* CPython adds one item before the size_t computation. Keep this
   separate from the bound on the complete mathematical allocation. *)
Definition generic_fits t l n :=
  valid_layout t l /\ 0 <= n < size_limit t /\ total t l n <= size_limit t.

Definition plain_fits t l (n : option Z) :=
  valid_layout t l /\ preheader l = 0 /\ inline_bytes l = 0 /\
  match n with
  | None => itemsize l = 0 /\ basicsize l <= size_limit t
  | Some k => 0 < itemsize l /\ 0 <= k /\ extent l k <= size_limit t
  end.

Lemma body_bounds t l n :
  valid_layout t l ->
  extent l n + itemsize l <= body t l n <
    extent l n + itemsize l + alignment t.
Proof.
  intros [Ha _]. unfold body. replace (extent l n + itemsize l)
    with (extent l (n+1)) by (unfold extent; ring).
  now apply padded_bounds.
Qed.

Lemma generic_capacity t l n :
  generic_fits t l n ->
  header t (shape l n) <= extent l n /\ extent l (n+1) <= body t l n /\
  body t l n <= total t l n <= size_limit t.
Proof.
  intros [Hv [Hn Hsize]]. pose proof (body_bounds t l n Hv) as Hb.
  destruct Hv as [_ [_ [Hi [Hp [Hx Hbase]]]]].
  unfold total in *. unfold extent in *. unfold shape in *.
  destruct (itemsize l =? 0); simpl in *; nia.
Qed.

Definition raw_extent l n := extent l (match n with Some k => k | None => 0 end).

Lemma plain_capacity t l n :
  plain_fits t l n ->
  header t n <= raw_extent l n <= size_limit t.
Proof.
  intros [[_ [_ [_ [_ [_ Hbase]]]]] [_ [_ Hsize]]].
  unfold shape in Hbase. unfold raw_extent. destruct n as [k|]; simpl in *.
  - destruct Hsize as [Hi [Hn Hsize]].
    assert (Hne : (itemsize l =? 0) = false) by (apply Z.eqb_neq; lia).
    rewrite Hne in Hbase. unfold extent in *. simpl in *. nia.
  - destruct Hsize as [Hi Hsize]. rewrite Hi in Hbase. unfold extent. simpl in *. nia.
Qed.

(* Only ready types with the corresponding initialization protocol are
   admissible. In particular raw_ok excludes GC linkage, nonstandard
   headers and allocation/deallocation protocols incompatible with the
   caller's object-domain block. *)
Record init_model (W O E : Type) := {
  layout_at : W -> O -> instance_layout -> Prop;
  raw_ok : W -> O -> Prop;
  fresh_id : W -> O -> Prop;
  has_header : W -> O -> O -> option Z -> Prop;
  initialize : O -> option Z -> W -> O -> W -> Prop;
  no_memory : W -> E -> W -> Prop;
  default_allocator : W -> O -> bool;
  invoke_alloc : O -> Z -> effect W O E
}.

Arguments layout_at {W O E} _.
Arguments raw_ok {W O E} _.
Arguments fresh_id {W O E} _.
Arguments has_header {W O E} _.
Arguments initialize {W O E} _.
Arguments no_memory {W O E} _.
Arguments default_allocator {W O E} _.
Arguments invoke_alloc {W O E} _.

Section Operations.
  Context {W O E : Type}.
  Variable m : init_model W O E.

  Definition installed cls n w x after :=
    fresh_id m w x /\ initialize m cls n w x after /\ has_header m after x cls n.

  (* On an existing compatible block initialization cannot fail.
     Passing NULL invokes PyErr_NoMemory without touching the block. *)
  Definition initialize_block cls n (present : bool) : effect W O E :=
    fun w out after =>
      match present, out with
      | true, Returned x => installed cls n w x after
      | false, Raised e => no_memory m w e after
      | _, _ => False
      end.

  Definition generic_alloc cls l n : effect W O E :=
    fun w out after =>
      match out with
      | Returned x => installed cls (shape l n) w x after
      | Raised e => no_memory m w e after
      end.

  (* tp_new does not inspect the argument tuple or keywords. A custom
     tp_alloc slot can run arbitrary code and raise a different error. *)
  Definition generic_new cls l : effect W O E :=
    fun w => if default_allocator m w cls
             then generic_alloc cls l 0 w else invoke_alloc m cls 0 w.

  Lemma new_default cls l w :
    default_allocator m w cls = true ->
    generic_new cls l w = generic_alloc cls l 0 w.
  Proof. intros H. unfold generic_new. now rewrite H. Qed.

  Lemma new_custom cls l w :
    default_allocator m w cls = false ->
    generic_new cls l w = invoke_alloc m cls 0 w.
  Proof. intros H. unfold generic_new. now rewrite H. Qed.

  Lemma malloc_then_init cls n w out after :
    (exists present, initialize_block cls n present w out after) <->
    match out with
    | Returned x => installed cls n w x after
    | Raised e => no_memory m w e after
    end.
  Proof.
    split.
    - intros [[] H]; destruct out; simpl in *; tauto.
    - intros H. destruct out; [exists true|exists false]; exact H.
  Qed.
End Operations.
