From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import BufferAccess.
From SnakeEyes.CPython Require Import Fields SizeDispatch InitVar BufferCode BufferMethods
  BufferFillExport BufferProviderCount ByteArrayView ByteArrayExports.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* A fixed family of bytearrays with a common type and method table.
   Only lengths and data addresses are fixed. The exporter does not
   read any of the bytes, so the client can keep its data permissions. *)
Record bytearray_description (Id : Type) := ByteArrayDescription {
  array_member : Id -> bool;
  array_length : Id -> Z;
  array_address : Id -> loc;
  array_empty : loc;
  array_type : loc;
  array_methods_table : loc;
  array_get_slot : addr;
  array_drop_slot : addr
}.
Arguments array_member {Id} _.
Arguments array_length {Id} _.
Arguments array_address {Id} _.
Arguments array_empty {Id} _.
Arguments array_type {Id} _.
Arguments array_methods_table {Id} _.
Arguments array_get_slot {Id} _.
Arguments array_drop_slot {Id} _.

Section Model.
  Context {W Id E : Type}.
  Variable d : bytearray_description Id.
  Variable fail : buffer_error -> W -> E -> W -> Prop.
  Variable drop : Id -> option E -> W -> W -> Prop.

  Definition array_model : access_model W Id loc unit loc E :=
    AccessModel W Id loc unit loc E (λ _ x, if array_member d x then Some tt else None)
      (λ _ x flags, filled_export fail x (array_address d x) (array_length d x) false flags)
      fail (λ _ x, if array_member d x then Some tt else None)
      (λ _ _ _ w mid, mid = w) drop.

  Lemma array_valid_acquire x flags w out after :
    array_member d x = true -> bad_flags flags = false -> acquire array_model x flags w out after ->
    ∃ i, out = Returned i ∧ provider i = x ∧
      contents i = byte_buffer (array_address d x) (array_length d x) false flags ∧ after = w.
  Proof.
    intros Hx Hgood [Hout _]. cbn [array_model get_slot get_effect] in Hout.
    rewrite Hgood Hx in Hout. destruct out as [i|err].
    - destruct Hout as [Hfill Hi]. apply fill_success in Hfill as [_ [_ ->]].
      exists i. rewrite Hi. done.
    - rewrite /filled_export /fill_info Hgood andb_false_r in Hout. destruct Hout as [Hbad _].
      discriminate.
  Qed.
End Model.

Section Rows.
  Context `{Countable Id, !refinedcG Σ}.
  Variable d : bytearray_description Id.
  Variable ptr : Id -> loc.
  Implicit Types (table next : gmap loc (export_view Id loc)) (w : object_heap Id).

  Definition array_auxiliary (p : loc) (i : issued loc Id loc) :=
    ⌜array_member d (provider i) = true ∧ ticket_id i = p⌝%I : iProp Σ.

  Definition array_slots : iProp Σ :=
    (ptr_field (array_type d) struct__typeobject "tp_as_buffer" (array_methods_table d) ∗
      nullable_method (array_methods_table d) struct_buffer "bf_getbuffer" (Some (array_get_slot d)) ∗
      nullable_method (array_methods_table d) struct_buffer "bf_releasebuffer" (Some (array_drop_slot d)))%I.

  Definition array_metadata x : iProp Σ :=
    (⌜(ptr x).2 ≠ 0 ∧ 0 ≤ array_length d x⌝ ∗ object_type (ptr x) (array_type d) ∗
      size_word (ptr x) (array_length d x) ∗
      ∃ q, array_route (ptr x) q (array_length d x) (array_address d x) (array_empty d))%I.

  Definition array_cell table x (entry : option (object_record Id)) : iProp Σ :=
    match entry with
    | Some _ => if array_member d x then
        (array_metadata x ∗ array_exports (ptr x) (provider_count table x))%I else emp%I
    | None => emp%I
    end.

  Definition array_rows table w := ([∗ map] x ↦ entry ∈ w, array_cell table x entry)%I.

  (* A ticket issue or retirement updates exactly one export count. *)
  Lemma open_array_row table w x :
    array_member d x = true -> live w x ->
    array_rows table w -∗ array_metadata x ∗ array_exports (ptr x) (provider_count table x) ∗
      (∀ next n, ⌜provider_update table x next n⌝ -∗
        array_metadata x -∗ array_exports (ptr x) n -∗ array_rows next w).
  Proof.
    iIntros (Hx [o Ho]) "Hrows".
    rewrite /array_rows (big_sepM_delete _ w x _ Ho).
    iDestruct "Hrows" as "[Hrow Hrows]". iEval (rewrite /array_cell Hx) in "Hrow".
    iDestruct "Hrow" as "[$ $]". iIntros (next n [Hn He]) "Hmeta Hcount".
    rewrite (big_sepM_delete _ w x _ Ho). iSplitL "Hmeta Hcount".
    - rewrite /array_cell Hx Hn. by iFrame.
    - iApply (big_sepM_mono with "Hrows"). intros y entry Hy.
      apply lookup_delete_Some in Hy as [Hne _]. rewrite /array_cell (He y ltac:(congruence)). done.
  Qed.
End Rows.
