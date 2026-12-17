From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import NativeMachine NativeFields NativeFraming
  NativeReclaim NativeAvailability.
From SnakeEyes.CPython Require Import VectorServices.

(* The mixed machine carries an exception identity. The C reader
   follows two distinct pointers, first to that exception and then to
   its type. The type alone cannot identify the pending exception. *)
Definition indicator_cell c := dispatch_thread c +ₗ 112.
Definition type_cell (obj : loc) := obj +ₗ 8.
Definition exception_pointer {Id} (ptr : pointers Id) (err : option Id) :=
  default NULL_loc (address_of ptr <$> err).

Definition pointer_field h l target :=
  has_layout_loc l void* ∧ heap_state_loc_in_bounds l 0 h ∧
    field_bytes h l (val_of_loc target).

Definition pending_fields {Id} (ptr : pointers Id) c err h :=
  pointer_field h (indicator_cell c) (exception_pointer ptr err) ∧
  match err with
  | None => True
  | Some e =>
      heap_state_loc_in_bounds (address_of ptr e) 0 h ∧
      pointer_field h (type_cell (address_of ptr e)) (exception_class c)
  end.

Definition pending_ready {Id} (ptr : pointers Id) c err (table : gmap addr function) h :=
  table !! occurred_at c = (None : option function) ∨ pending_fields ptr c err h.

Lemma pending_kept {Id} (ptr : pointers Id) c err h t :
  (∀ l n, heap_state_loc_in_bounds l n h -> heap_state_loc_in_bounds l n t) ->
  keeps_fields h t -> pending_fields ptr c err h -> pending_fields ptr c err t.
Proof.
  intros Hb Hf [Hread Hmore].
  have Hkeep : ∀ l a, pointer_field h l a -> pointer_field t l a.
  { intros l a [Hl [Hbound Hbytes]]. split; first done. split; [by apply Hb|by apply Hf]. }
  split; first by apply Hkeep. destruct err; last done.
  destruct Hmore as [He Htype]. split; [by apply Hb|by apply Hkeep].
Qed.

Lemma pending_grows {Id} (ptr : pointers Id) c err table h t :
  extends_heap h t -> pending_ready ptr c err table h -> pending_ready ptr c err table t.
Proof.
  intros Hgrow [H|H]; first by left. right.
  eapply (pending_kept _ _ _ h); [exact (λ l n, growing_bounds h t l n Hgrow)| |done].
  destruct Hgrow as [Hm [Ha _]]. by apply fields_grow.
Qed.

Lemma pending_after {Id} (ptr : pointers Id) c err σ τ :
  return_change σ τ -> pending_ready ptr c err σ.(st_fntbl) σ.(st_heap) ->
  pending_ready ptr c err τ.(st_fntbl) τ.(st_heap).
Proof.
  intros [Hfn Hb _ Hf] [H|H]; first by left; rewrite Hfn.
  right. by eapply pending_kept.
Qed.
