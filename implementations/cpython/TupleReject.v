From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Result Construction SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference Status.
From SnakeEyes.CPython Require Import ListSetError TupleSetFrame TupleSet.

Local Open Scope Z_scope.

Definition tuple_error e (shared : bool) :=
  if shared then tuple_bad_call e else setitem_error (ts_index e) (ts_message e).

Definition tuple_reason (shared : bool) := if shared then SharedTuple else InvalidSlot.

Section Rejection.
  Context `{Countable Id, !refinedcG Σ}.
  Variable effects : sequence_effects Id loc.
  Variable runtime : sequence_world Id -> option loc -> iProp Σ.
  Variable owned : loc -> Id -> iProp Σ.
  Local Notation model := (storage_construction effects).
  Local Notation drop := (λ x (_ : option loc), on_item_release effects x).

  Definition tuple_report e shared :=
    (□ ∀ w, runtime w None -∗ WP tuple_error e shared {{ _, ∃ err after,
       ⌜on_build_error effects (tuple_reason shared) w err after⌝ ∗ runtime after (Some err) }})%I.

  (* A rejected assignment consumes the new reference before reporting
     an error. Its finalizer may change the heap observed by the reporter. *)
  Lemma wp_tuple_refused e shared q y w (Φ : val -> iProp Σ) :
    decref_spec runtime owned drop (ts_xdec e) -∗ tuple_report e shared -∗
    optional_ref owned (Some y) (val_of_loc q) -∗ runtime w None -∗
    (∀ err after, ⌜reject_item model (tuple_reason shared) y w err after⌝ -∗
      int_result runtime status_code (Raised err) after (i2v (-1) i32) -∗ Φ (i2v (-1) i32)) -∗
    tuple_refused e shared q Φ.
  Proof.
    iIntros "#Hdrop #Hreport Hq Hw Hnext".
    iApply (wp_wand with "(Hdrop Hq Hw)"). iIntros (r) "H".
    iDestruct "H" as (mid Hrelease) "Hw".
    iApply (wp_wand with "(Hreport Hw)"). iIntros (u) "H".
    iDestruct "H" as (err after Herror) "Hw".
    iApply ("Hnext" $! err after with "[] [Hw]").
    - iPureIntro. by exists mid.
    - by iFrame.
  Qed.
End Rejection.
