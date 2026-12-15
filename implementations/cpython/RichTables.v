From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls.
From SnakeEyes.CAPI Require Import CString Stack.
From SnakeEyes.CPython Require Import Fields BufferRequest RichFrame.

Local Open Scope string_scope.

Definition rd_operator_text op :=
  match op with
  | Less => "<" | LessEqual => "<=" | Equal => "==" | Unequal => "!="
  | Greater => ">" | GreaterEqual => ">="
  end.

(* Checked by the extractor against both initializers in object.c. *)
Lemma rd_tables_match op :
  [4; 5; 2; 3; 0; 1]%Z !! Z.to_nat (comparison_code op) =
    Some (comparison_code (swapped op)) /\
  ["<"; "<="; "=="; "!="; ">"; ">="] !! Z.to_nat (comparison_code op) =
    Some (rd_operator_text op).
Proof. by destruct op. Qed.

Definition rd_index ly (table a : loc) :=
  ((Val table) at_offset{ly, PtrOp, IntOp i32} (use{IntOp i32} (Val a)))%E.

Section Tables.
  Context `{!refinedcG Σ}.
  Variable env : rich_symbols.

  Definition rd_swap_cell op : iProp Σ :=
    (let cell := rd_swaps env offset{it_layout i32}ₗ (comparison_code op) in
      ⌜has_layout_loc cell (it_layout i32)⌝ ∗
      ∃ q v, ⌜val_to_Z v i32 = Some (comparison_code (swapped op))⌝ ∗ cell ↦{q} v)%I.

  Definition rd_pointer_cell table op p : iProp Σ :=
    (let cell := table offset{void*}ₗ (comparison_code op) in
      ⌜has_layout_loc cell void*⌝ ∗ ∃ q, cell ↦{q} val_of_loc p)%I.

  Definition rd_name_cell := rd_pointer_cell (rd_names env).

  Lemma wp_rd_swapped a i op (Φ : val -> iProp Σ) :
    has_layout_loc a (it_layout i32) -> val_to_Z i i32 = Some (comparison_code op) ->
    a ↦ i -∗ rd_swap_cell op -∗
    (∀ v, ⌜val_to_Z v i32 = Some (comparison_code (swapped op))⌝ -∗
      a ↦ i -∗ rd_swap_cell op -∗ Φ v) -∗
    WP (use{IntOp i32} (rd_index (it_layout i32) (rd_swaps env) a))%E {{ Φ }}.
  Proof.
    iIntros (Ha Hi) "Ha [%Hcell Hslot] Hnext".
    iDestruct "Hslot" as (q v Hv) "Hslot".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hslot") as "#Hbounds".
    rewrite /rd_index. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Ha Hi with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_ptr_offset with "Hbounds"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|done|exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Hslot". rewrite (mem_cast_id_int _ _ _ Hv).
    iApply ("Hnext" with "[] Ha [Hslot]"); first done.
    iSplit; first done. iExists q, v. by iFrame.
  Qed.

  Lemma read_rd_pointer table a i op p :
    has_layout_loc a (it_layout i32) -> val_to_Z i i32 = Some (comparison_code op) ->
    ⊢ reads_ptr (a ↦ i ∗ rd_pointer_cell table op p)
      (use{PtrOp} (rd_index void* table a))%E p.
  Proof.
    intros Ha Hi. iIntros "!>" (Φ) "[Ha [%Hcell Hslot]] Hnext".
    iDestruct "Hslot" as (q) "Hslot".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hslot") as "#Hbounds".
    rewrite /rd_index. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Ha Hi with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_ptr_offset with "Hbounds"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hslot". rewrite mem_cast_id_loc.
    iApply ("Hnext" with "[$Ha Hslot]"). iSplit; first done. by iExists q.
  Qed.

  Lemma read_rd_operator a i op p :
    has_layout_loc a (it_layout i32) -> val_to_Z i i32 = Some (comparison_code op) ->
    ⊢ reads_ptr (a ↦ i ∗ rd_name_cell op p)
      (use{PtrOp} (rd_index void* (rd_names env) a))%E p.
  Proof. apply read_rd_pointer. Qed.
End Tables.
