From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeLocals NativeCells
  NativeInitialize NativeWrite NativeReturn NativeActivation NativeReply.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices.

(* Each component names a slot chosen by the standard CallS rule.
   The five arguments follow the three local variables in allocation
   order, and precede them in the release order. *)
Record dispatch_slots := DispatchSlots {
  ds_thread : loc;
  ds_callable : loc;
  ds_args : loc;
  ds_flags : loc;
  ds_names : loc;
  ds_reply : loc;
  ds_count : loc;
  ds_function : loc
}.

Definition ds_parameters d :=
  [ds_thread d; ds_callable d; ds_args d; ds_flags d; ds_names d].
Definition ds_locals d := [ds_reply d; ds_count d; ds_function d].
Definition dispatch_frame c d := installed (dispatch_body c) (ds_parameters d) (ds_locals d).
Definition dispatch_layout d :=
  has_layout_loc (ds_thread d) void* ∧ has_layout_loc (ds_callable d) void* ∧
  has_layout_loc (ds_args d) void* ∧ has_layout_loc (ds_flags d) (it_layout u64) ∧
  has_layout_loc (ds_names d) void* ∧ has_layout_loc (ds_reply d) void* ∧
  has_layout_loc (ds_count d) (it_layout i64) ∧ has_layout_loc (ds_function d) void*.

Lemma dispatch_layout_args c p :
  Forall2 has_layout_val (vector_values (public_sites c) p) (f_args (dispatch_body c)).*2.
Proof. repeat constructor. Qed.

Lemma dispatch_allocated c p σ args locals h :
  frame_storage (dispatch_body c) (vector_values (public_sites c) p) σ args locals h ->
  ∃ d, args = ds_parameters d ∧ locals = ds_locals d ∧ dispatch_layout d.
Proof.
  intros [Ha [Hl _]].
  change (Forall2 has_layout_loc args [void*;void*;void*;it_layout u64;void*]) in Ha.
  change (Forall2 has_layout_loc locals [void*;it_layout i64;void*]) in Hl.
  repeat match goal with
    | H : Forall2 has_layout_loc _ _ |- _ => inversion H; subst; clear H
    end.
  eexists (DispatchSlots _ _ _ _ _ _ _ _). split; first reflexivity.
  split; first reflexivity. by repeat split.
Qed.

Definition function_saved d slot h :=
  local_update h (ds_function d) poison_ptr (val_of_loc (selected_slot slot)).
Definition count_saved d h :=
  local_update h (ds_count d) poison_ptr (i2v 0 i64).
Definition callback_heap d (slot : option addr) current :=
  match slot with Some _ => current | None => count_saved d current end.
Definition dispatcher_heap d slot h := callback_heap d slot (function_saved d slot h).

Definition vector_readable c p d h := readable (ds_parameters d) (vector_values (public_sites c) p) h.
Definition dispatch_snapshot c p d slot h current :=
  let first := function_saved d slot h in
  vector_readable c p d h ∧ stack_bytes (ds_function d) poison_ptr 0 h.(hs_heap) ∧
  vector_readable c p d first ∧
  stack_bytes (ds_function d) (val_of_loc (selected_slot slot)) 0 first.(hs_heap) ∧
  heap_state_invariant first ∧
  (slot = None ->
    stack_bytes (ds_count d) poison_ptr 0 current.(hs_heap) ∧
    vector_readable c p d (count_saved d current) ∧
    stack_bytes (ds_count d) (i2v 0 i64) 0 (count_saved d current).(hs_heap)).
Definition dispatch_inputs c p d slot h :=
  dispatch_snapshot c p d slot h (function_saved d slot h).

Definition dispatch_reply c p d (slot : option addr) : return_rule :=
  match slot with
  | Some _ => save_reply (dispatch_frame c d) (ds_parameters d)
      (vector_values (public_sites c) p) (ds_reply d) void* poison_ptr
  | None => after_release (dispatch_frame c d)
  end.
