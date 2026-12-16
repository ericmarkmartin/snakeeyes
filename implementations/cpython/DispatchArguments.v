From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.CAPI Require Import NativeMachine NativeCells NativeReply NativeArguments.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchStorage DispatchLabels.

(* The original argument array is NULL and nargsf is zero. On the
   fallback route the masked, signed count comes from its own local. *)
Definition ds_parameters_at c p d h :=
  stack_bytes (ds_thread d) (val_of_loc (dispatch_thread c)) 0 h.(hs_heap) ∧
  stack_bytes (ds_callable d) (val_of_loc p) 0 h.(hs_heap) ∧
  stack_bytes (ds_args d) (val_of_loc NULL_loc) 0 h.(hs_heap) ∧
  stack_bytes (ds_flags d) (i2v 0 u64) 0 h.(hs_heap) ∧
  stack_bytes (ds_names d) (val_of_loc NULL_loc) 0 h.(hs_heap).

Lemma ds_values c p d h : vector_readable c p d h -> ds_parameters_at c p d h.
Proof.
  unfold vector_readable, readable, ds_parameters, vector_values.
  intros H. repeat match goal with H : Forall2 _ _ _ |- _ => inversion H; subst; clear H end.
  by split_and!.
Qed.

Lemma fast_arguments c p d h :
  dispatch_layout d -> vector_readable c p d h ->
  Forall2 (input_value h) (ds_direct_inputs d) (fast_values p).
Proof.
  intros (_ & Hp & Ha & Hf & Hn & _) H.
  destruct (ds_values _ _ _ _ H) as (_ & Hp' & Ha' & Hf' & Hn').
  unfold ds_direct_inputs, fast_values.
  repeat (constructor; first solve [apply input_pointer; done | apply input_zero; done]). done.
Qed.

Lemma slow_arguments c p d h :
  dispatch_layout d -> vector_readable c p d h ->
  stack_bytes (ds_count d) (i2v 0 i64) 0 h.(hs_heap) ->
  Forall2 (input_value h) (ds_slow_inputs d) (slow_values c p).
Proof.
  intros (Ht & Hp & Ha & _ & Hn & _ & Hc & _) H Hc'.
  destruct (ds_values _ _ _ _ H) as (Ht' & Hp' & Ha' & _ & Hn').
  unfold ds_slow_inputs, slow_values.
  repeat (constructor; first solve [apply input_pointer; done | apply input_zero; done]). done.
Qed.

Lemma check_arguments {Id} (ptr : pointers Id) c p d h r :
  dispatch_layout d -> vector_readable c p d h ->
  stack_bytes (ds_reply d) (exit_value ptr r) 0 h.(hs_heap) ->
  Forall2 (input_value h) (ds_check_inputs d) (check_values c p (exit_value ptr r)).
Proof.
  intros (Ht & Hp & _ & _ & _ & Hr & _) H Hr'.
  destruct (ds_values _ _ _ _ H) as (Ht' & Hp' & _).
  unfold ds_check_inputs, check_values.
  constructor; first by apply input_pointer. constructor; first by apply input_pointer.
  constructor; first by destruct r; apply input_pointer. by repeat constructor.
Qed.
