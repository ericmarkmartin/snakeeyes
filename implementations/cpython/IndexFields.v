From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import Fields FeatureSizes Payload TypeOps IndexedCode.

Local Open Scope string_scope.

Definition index_bit kind : Z :=
  match kind with ListPayload => 25 | TuplePayload => 26 end.

Definition list_item_expr (a b : loc) :=
  (use{PtrOp} ((!{PtrOp} ((UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a)))
      at{struct_listobject} "ob_item")) at_offset{void*, PtrOp, IntOp ssize_t}
      (use{IntOp ssize_t} (Val b))))%E.

Definition item_expr kind :=
  match kind with ListPayload => list_item_expr | TuplePayload => tuple_item_expr end.

Section Entries.
  Context `{!refinedcG Σ}.

  Definition list_entry p i t : iProp Σ :=
    (∃ arr, ptr_field p struct_listobject "ob_item" arr ∗
      loc_in_bounds (arr offset{void*}ₗ i) 0 ∗
      ⌜has_layout_loc (arr offset{void*}ₗ i) void*⌝ ∗
      ∃ q, (arr offset{void*}ₗ i) ↦{q} val_of_loc t)%I.

  Definition item_entry kind :=
    match kind with ListPayload => list_entry | TuplePayload => tuple_entry end.

  Lemma read_list_item a b p iv i t :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some i ->
    ⊢ reads_ptr (a ↦ val_of_loc p ∗ b ↦ iv ∗ list_entry p i t)
        (list_item_expr a b) t.
  Proof.
    intros Ha Hb Hi. iIntros "!>" (Φ) "(Ha & Hb & Hentry) HΦ".
    iDestruct "Hentry" as (arr) "(Htable & #Hitem & %Hlayout & Hcell)".
    iDestruct "Hcell" as (q) "Hcell".
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iPoseProof (read_field _ _ _ struct_listobject "ob_item" arr
      ltac:(by eexists) with "Hcast") as "#Htable_read".
    rewrite /list_item_expr. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    set table := (!{PtrOp} ((UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a)))
      at{struct_listobject} "ob_item"))%E. wp_bind. subst table.
    iApply ("Htable_read" with "[$Ha $Htable]"). iIntros "[Ha Htable]".
    wp_bind. iApply (wp_ptr_offset with "Hitem"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_deref with "Hcell"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc.
    iApply ("HΦ" with "[$Ha $Hb Htable Hcell]"). iExists arr. iFrame "Htable Hitem".
    iSplit; first done. by iExists q.
  Qed.

  Lemma read_item_expr kind a b p iv i t :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some i ->
    ⊢ reads_ptr (a ↦ val_of_loc p ∗ b ↦ iv ∗ item_entry kind p i t)
        (item_expr kind a b) t.
  Proof. destruct kind; [apply read_list_item|apply read_tuple_item]. Qed.

  Context {W O E : Type}.
  Variable model : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition selected_cell kind p w i (item : option O) : iProp Σ :=
    match item with
    | None => True
    | Some x =>
        ⌜live w x /\ (address w x).2 <> 0⌝ ∗ loc_in_bounds (address w x) 0 ∗
        item_entry kind p i (address w x)
    end%I.

  Definition array_fields kind p w items i : iProp Σ :=
    (has_feature p (index_bit kind) ∗ var_size p (Z.of_nat (length items)) ∗
      selected_cell kind p w i (at_index items i))%I.

  (* A read borrows the family flag, length and the selected pointer cell.
     Empty and out-of-bounds reads have no storage obligation for ob_item.
     The full receiver and interpreter state are available to callees again
     after the read, including when an error setter runs. *)
  Definition array_heap kind : iProp Σ :=
    (□ ∀ p o w items i, ⌜contents model kind w o = Some items⌝ -∗
      receiver p o -∗ runtime w None -∗
      array_fields kind p w items i ∗
        (array_fields kind p w items i -∗ receiver p o ∗ runtime w None))%I.
End Entries.
