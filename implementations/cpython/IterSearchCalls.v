From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Search IterSearch Protocol
  IteratorObjects IteratorDispatch Iteration Calls.
From SnakeEyes.CAPI Require Import Unary Stack Branch Reference Calls Status Iteration Exception.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers Thread HashCondition
  IterSearchFrame IterSearchAdvance.

Local Open Scope string_scope.

Definition scan_step_label {E} (out : api_result (option bool) E) :=
  match out with Returned obs => scan_branch obs | Raised _ => "Fail" end.

Definition scan_comparison {E} (out : api_result bool E) :=
  match out with Returned b => Returned (Some b) | Raised e => Raised e end.

Section Calls.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable protocol : search_protocol W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver cursor owned : loc -> O -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : scan_symbols.

  Local Notation iters := (search_iterators protocol).
  Local Notation caps := (features (iterator_objects iters)).

  (* The local iterator owns a separate strong reference. Its ability
     to advance must hold in the worlds left by arbitrary callbacks. *)
  Definition scan_iterator_valid : iProp Σ :=
    (□ ∀ i it w, cursor i it -∗ runtime w None -∗
      ⌜supports CheckIterator (caps w it) = true⌝ ∗ cursor i it ∗ runtime w None)%I.

  Definition scan_live (ref : loc -> O -> iProp Σ) : iProp Σ :=
    (□ ∀ r x w, ref r x -∗ runtime w None -∗
      loc_in_bounds r 0 ∗ ref r x ∗ runtime w None)%I.

  (* Py_DECREF consumes a non-null owned reference. The cursor and item
     releases use the same symbol but may have different effects. *)
  Definition scan_drop (ref : loc -> O -> iProp Σ) (release : O -> option E -> W -> W -> Prop)
      : iProp Σ :=
    (□ ∀ r x w err, ref r x -∗ runtime w err -∗ WP call_ptr (sc_decref env) r
      {{ _, ∃ after, ⌜release x err w after⌝ ∗ runtime after err }})%I.

  Definition scan_get_calls : iProp Σ :=
    (scan_live receiver ∗ scan_live cursor ∗
      get_iter_spec runtime receiver cursor caps (iteration_slot iters)
        (iterator_route iters) Synchronous (sc_get_iter env))%I.

  Definition scan_next_calls : iProp Σ :=
    (scan_iterator_valid ∗ scan_live owned ∗
      next_spec runtime cursor owned caps (advance_search protocol)
        (search_stop protocol) (clear_stop protocol) (sc_next env) ∗
      occurred_spec runtime class (sc_occurred env) ∗ indicator_safe runtime class)%I.

  Definition scan_compare_calls : iProp Σ :=
    ((□ ∀ r x, owned r x -∗ receiver r x ∗ (receiver r x -∗ owned r x)) ∗
      comparison_spec runtime receiver owned (search_comparison protocol)
        RichBool (sc_compare env) ∗ scan_drop owned (release_item protocol))%I.

  Definition scan_drop_it := scan_drop cursor (release_iterator iters).

  Definition scan_loop_calls : iProp Σ := (scan_next_calls ∗ scan_compare_calls ∗ scan_drop_it)%I.

  (* A null result can carry either supported encoding of a null
     pointer. Reload the exact bytes stored by the call. *)
  Lemma wps_store_absent blocks Φ a v join miss hit :
    val_to_loc v = Some NULL_loc ->
    a ↦|void*| -∗ (a ↦|void*| -∗ WPs Goto miss {{blocks, Φ}}) -∗
    WPs (Val a <-{PtrOp} Val v;
      IfS (IntOp i32) (Some join)
        (BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val a))%E (Val NULL_loc))
        (Goto miss) (Goto hit)) {{blocks, Φ}}.
  Proof.
    iIntros (Hv) "Ha Hnext".
    iApply (wps_store _ _ _ PtrOp with "Ha"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (Ha) "Ha". wps_bind. wp_bind.
    iApply (wp_reference_load _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    iApply "Hnext". by iApply (forget_reference _ _ _ Ha Hv with "Ha").
  Qed.

  Lemma wps_store_present blocks Φ a v r join miss hit :
    val_to_loc v = Some r -> r.2 <> 0 ->
    loc_in_bounds r 0 -∗ a ↦|void*| -∗ (a ↦ val_of_loc r -∗ WPs Goto hit {{blocks, Φ}}) -∗
    WPs (Val a <-{PtrOp} Val v;
      IfS (IntOp i32) (Some join)
        (BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val a))%E (Val NULL_loc))
        (Goto miss) (Goto hit)) {{blocks, Φ}}.
  Proof.
    iIntros (Hv Hnz) "#Hr Ha Hnext".
    destruct (val_of_to_loc _ _ Hv) as [->|[-> ->]]; last done.
    iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
    iIntros (Ha) "Ha". wps_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_test_nonnull with "Hr"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    by iApply "Hnext".
  Qed.
End Calls.
