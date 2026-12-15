From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields TruthDispatch GCTrackCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma gc_link_layout :
  ly_size struct_gc_head = 16%nat /\
  offset_of (sl_members struct_gc_head) "_gc_next" = Some 0%nat /\
  offset_of (sl_members struct_gc_head) "_gc_prev" = Some 8%nat.
Proof. done. Qed.

Definition gc_head p := p offset{it_layout u8}ₗ (-16).

Inductive direction := NextLink | PreviousLink.
Definition link_field d := if d is NextLink then "_gc_next" else "_gc_prev".
Definition link_address p d := p at{struct_gc_head}ₗ (link_field d).

(* A direct pointer cast preserves provenance. The masked previous
   address written by SET_PREV is used only as a number here. *)
Inductive link := Numeric (n : Z) | Pointer (p : loc).
Definition link_number k := match k with Numeric n => n | Pointer p => p.2 end.
Definition link_value k v :=
  val_to_Z v u64 = Some (link_number k) ∧
  match k with
  | Numeric _ => True
  | Pointer p => ∃ id, p.1 = ProvAlloc (Some id) ∧ val_to_byte_prov v = Some id
  end.

Section Links.
  Context `{!refinedcG Σ}.

  Definition link_cell p d k : iProp Σ :=
    (loc_in_bounds p (ly_size struct_gc_head) ∗
      ⌜has_layout_loc (link_address p d) (it_layout u64)⌝ ∗
      ∃ v, ⌜link_value k v⌝ ∗ link_address p d ↦ v)%I.

  Lemma valid_link p d k : ⊢ valid_pointer (link_cell p d k) p.
  Proof.
    iIntros "!> (#Hb & _ & Hcell)". iDestruct "Hcell" as (v [Hv _]) "Hcell".
    iSplit; first by iApply (loc_in_bounds_shorten with "Hb"); lia.
    iApply (alloc_alive_loc_mono (link_address p d)); first done.
    iApply (heap_mapsto_alive with "Hcell"). by rewrite (val_to_Z_length _ _ _ Hv).
  Qed.

  Lemma wp_link_value R p (Φ : val -> iProp Σ) :
    valid_pointer R p -∗ R -∗ (∀ v, ⌜link_value (Pointer p) v⌝ -∗ R -∗ Φ v) -∗
    WP UnOp (CastOp (IntOp u64)) PtrOp (Val p) {{ Φ }}.
  Proof.
    iIntros "#Hvalid HR Hnext".
    iAssert (loc_in_bounds p 0) as "#Hb"; first by iDestruct ("Hvalid" with "HR") as "[$ _]".
    iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[id Hid].
    iDestruct (loc_in_bounds_in_range_size_t with "Hb") as %Hrange.
    destruct (val_of_Z_is_Some (Some id) u64 p.2 Hrange) as [v Hv].
    iApply (wp_cast_ptr_int _ _ _ _ _ _ (val_to_of_loc p) Hid Hv).
    iSplit; first by iDestruct ("Hvalid" with "HR") as "[_ $]".
    iNext. iApply ("Hnext" with "[] HR"). iPureIntro. split; first by eapply val_to_of_Z.
    exists id. split; first done. by eapply val_of_Z_to_prov.
  Qed.

  Lemma wp_link_pointer R p v (Φ : val -> iProp Σ) :
    link_value (Pointer p) v -> valid_pointer R p -∗ R -∗
    (R -∗ Φ (val_of_loc p)) -∗ WP UnOp (CastOp PtrOp) (IntOp u64) (Val v) {{ Φ }}.
  Proof.
    iIntros ([Hv [id [Hid Hprov]]]) "#Hvalid HR Hnext".
    iAssert (loc_in_bounds p 0) as "#Hb"; first by iDestruct ("Hvalid" with "HR") as "[$ _]".
    have Heq : p = (ProvAlloc (Some id), p.2) by rewrite -Hid; destruct p.
    iApply (wp_cast_int_ptr_alive _ _ _ _ _ _ Hv Hprov Heq with "Hb").
    iSplit; first by iDestruct ("Hvalid" with "HR") as "[_ $]".
    iNext. by iApply "Hnext".
  Qed.

  Lemma link_member d : is_Some (index_of (sl_members struct_gc_head) (link_field d)).
  Proof. destruct d; by eexists. Qed.

  Lemma wp_read_link a p d k (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗ link_cell p d k -∗
    (∀ v, ⌜link_value k v⌝ -∗ a ↦ val_of_loc p -∗ link_cell p d k -∗ Φ v) -∗
    WP (use{IntOp u64} ((use{PtrOp} (Val a)) at{struct_gc_head} (link_field d)))%E {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha (#Hb & %Hl & Hcell) Hnext". iDestruct "Hcell" as (v Hv) "Hcell".
    wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_get_member _ _ p struct_gc_head (link_field d) with "Hb");
      [apply val_to_of_loc|apply link_member|].
    iNext. fold (link_address p d).
    iApply (wp_deref with "Hcell"); [by right|apply val_to_of_loc|done|exact (val_to_Z_length _ _ _ (proj1 Hv))|].
    iNext. iIntros (st) "Hcell". rewrite (mem_cast_id_int _ _ _ (proj1 Hv)).
    iApply ("Hnext" with "[] Ha [Hcell]"); first done.
    iFrame "Hb". iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma wps_write_link blocks Φ a p d k k' (v : val) s :
    has_layout_loc a void* -> link_value k' v ->
    a ↦ val_of_loc p -∗ link_cell p d k -∗
    (a ↦ val_of_loc p -∗ link_cell p d k' -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (((use{PtrOp} (Val a)) at{struct_gc_head} (link_field d)) <-{IntOp u64} Val v; s)
      {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha (#Hb & %Hl & Hcell) Hnext". iDestruct "Hcell" as (u [Hu _]) "Hcell".
    wps_bind. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_get_member _ _ p struct_gc_head (link_field d) with "Hb");
      [apply val_to_of_loc|apply link_member|].
    iNext. fold (link_address p d).
    iPoseProof (forget_int _ _ _ _ Hl Hu with "Hcell") as "Hcell".
    iApply (wps_store _ _ _ (IntOp u64) with "Hcell"); first exact (val_to_Z_length _ _ _ (proj1 Hv)).
    iIntros (_) "Hcell". iApply ("Hnext" with "Ha [Hcell]").
    iFrame "Hb". iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma wp__Py_AS_GC api p :
    fntbl_entry api impl__Py_AS_GC -∗ loc_in_bounds (gc_head p) 16 -∗
    WP call_ptr api p {{ v, ⌜v = val_of_loc (gc_head p)⌝ }}.
  Proof.
    iIntros "Hapi #Hb". iApply (wp_one_local "op" "gc" with "Hapi"); [done|done|done|].
    iIntros (a m Ha) "Ha Hm". iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_right_operand. iPoseProof (read_local _ p Ha) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wp_ptr_neg_offset _ _ p _ _ 16 with "[]"); [apply val_to_of_loc|done| |].
    { iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iNext. fold (gc_head p). iApply (wps_store _ _ _ PtrOp with "Hm"); first apply val_of_loc_n_length.
    iIntros (Hm) "Hm". wps_bind. iPoseProof (read_local _ (gc_head p) Hm) as "#Hread2".
    iPoseProof (read_cast with "Hread2") as "#Hcast2".
    iApply ("Hcast2" with "Hm"). iIntros "Hm". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm". by iFrame.
  Qed.
End Links.
