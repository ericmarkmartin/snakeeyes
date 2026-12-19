From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeStart NativeLocals NativeInitialize NativeReserve NativeWords.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchStorage.

(* The dispatcher holds three locals and five arguments. The next
   reservation starts after all eight words, including the reply
   local that is still uninitialized during the call. *)
Lemma reserve_dispatch_stages base future c p slot σ n :
  reserve base future σ (4+n) ->
  ∃ d h, dispatch_layout d ∧
    frame_storage (dispatch_body c) (vector_values (public_sites c) p)
      σ (ds_parameters d) (ds_locals d) h ∧
    reserve base future (entry_state σ h) n ∧
    reserve base future (entry_state σ (function_saved d slot h)) n ∧
    reserve base future (entry_state σ (dispatcher_heap d slot h)) n.
Proof.
  intros H.
  destruct (reserve_word_frame _ _ _ 4 n (dispatch_body c) (vector_values (public_sites c) p)
    eq_refl eq_refl ltac:(repeat constructor) ltac:(repeat constructor)
    ltac:(repeat constructor) H)
    as (lo & hi & args & locals & h & Hframe & Hslots & Hnext).
  destruct (dispatch_allocated _ _ _ _ _ _ Hframe) as (d & -> & -> & Hl).
  exists d,h. split; first done. split; first done.
  unfold ds_locals in Hslots. rewrite !Forall_cons in Hslots.
  destruct Hslots as (_ & Hcount & Hfn & _).
  have Hfirst : writes_within lo hi h (function_saved d slot h).
  { apply write_local_within; [by split|done|done|done]. }
  split; first by apply Hnext; split.
  split; first by apply Hnext.
  apply Hnext. destruct slot; first done.
  apply write_local_within; done.
Qed.

Lemma reserve_dispatch base future c p slot σ n :
  reserve base future σ (4+n) ->
  ∃ d h, dispatch_layout d ∧
    frame_storage (dispatch_body c) (vector_values (public_sites c) p)
      σ (ds_parameters d) (ds_locals d) h ∧
    reserve base future (entry_state σ (dispatcher_heap d slot h)) n.
Proof.
  intros H.
  destruct (reserve_dispatch_stages _ _ c p slot σ n H)
    as (d & h & Hl & Hframe & _ & _ & Hroom).
  by exists d,h.
Qed.
