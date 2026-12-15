From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields GCInterpreter GCAllocCode.

Local Open Scope string_scope.

Lemma link_layout :
  ly_size struct_gc_generation = 24%nat /\
  offset_of (sl_members struct_gc_generation) "head" = Some 0%nat /\
  offset_of (sl_members struct_gc_generation) "threshold" = Some 16%nat /\
  offset_of (sl_members struct_gc_generation) "count" = Some 20%nat /\
  offset_of (sl_members struct__gc_runtime_state) "generations" = Some 24%nat /\
  offset_of (sl_members struct__gc_runtime_state) "enabled" = Some 12%nat /\
  offset_of (sl_members struct__gc_runtime_state) "collecting" = Some 200%nat /\
  ly_size struct__gc_runtime_state = 240%nat.
Proof. done. Qed.

Lemma gc_shared_layout :
  struct_gc_head = GCTrackCode.struct_gc_head /\
  struct__ts = GCTrackCode.struct__ts /\ struct__is = GCTrackCode.struct__is.
Proof. repeat split; apply struct_layout_eq; done. Qed.

Definition young_generation state := state at{struct__gc_runtime_state}ₗ "generations".
Definition young_head interp :=
  (young_generation (interpreter_gc interp)) at{struct_gc_generation}ₗ "head".
Definition young_expr (a : loc) :=
  (((use{PtrOp} (Val a)) at{struct__gc_runtime_state} "generations")
     at_offset{layout_of struct_gc_generation,PtrOp,IntOp i32} (i2v 0 i32))%E.

Definition young_field state name :=
  (young_generation state) at{struct_gc_generation}ₗ name.

Section Fields.
  Context `{!refinedcG Σ}.

  Lemma read_gc_state a t interp :
    has_layout_loc a void* -> loc_in_bounds interp (ly_size struct__is) -∗
    reads_ptr (a ↦ val_of_loc t ∗ interpreter_field t interp)
      (&((!{PtrOp} ((!{PtrOp} (Val a)) at{struct__ts} "interp")) at{struct__is} "gc"))%E
      (interpreter_gc interp).
  Proof.
    intros Ha. iIntros "#Hb !>" (Φ) "[Ha Hfield] HΦ".
    iPoseProof (read_local _ t Ha) as "#Hlocal".
    iPoseProof (read_field _ _ _ struct__ts "interp" interp
      ltac:(by eexists) with "Hlocal") as "#Hinterp".
    set field := (!{PtrOp} ((!{PtrOp} (Val a)) at{struct__ts} "interp"))%E.
    rewrite /AddrOf. wp_bind. subst field. iApply ("Hinterp" with "[$Ha $Hfield]"). iIntros "[Ha Hfield]".
    iApply (wp_get_member _ _ _ struct__is "gc" with "Hb"); [apply val_to_of_loc|by eexists|].
    iNext. by iApply ("HΦ" with "[$Ha $Hfield]").
  Qed.

  Lemma young_bounds s :
    loc_in_bounds s (ly_size struct__gc_runtime_state) -∗
    loc_in_bounds (young_generation s) (ly_size struct_gc_generation).
  Proof.
    iIntros "#Hb". iApply (loc_in_bounds_offset with "Hb"); first done.
    all: change (young_generation s) with (s +ₗ 24).
    all: try change (ly_size struct__gc_runtime_state) with 240%nat.
    all: try change (ly_size struct_gc_generation) with 24%nat.
    all: destruct s; simpl; lia.
  Qed.

  Lemma read_young a state :
    has_layout_loc a void* -> loc_in_bounds state (ly_size struct__gc_runtime_state) -∗
    reads_ptr (a ↦ val_of_loc state) (young_expr a) (young_generation state).
  Proof.
    intros Ha. iIntros "#Hb !>" (Φ) "Ha HΦ".
    iPoseProof (young_bounds with "Hb") as "#Hy".
    rewrite /young_expr. iApply wp_right_operand. wp_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_get_member _ _ _ struct__gc_runtime_state "generations" with "Hb");
      [apply val_to_of_loc|by eexists|]. iNext.
    iApply (wp_ptr_offset _ _ (young_generation state) _ _ 0);
      [apply val_to_of_loc|done| |].
    { rewrite offset_loc_0. iApply (loc_in_bounds_shorten with "Hy"). lia. }
    iNext. rewrite offset_loc_0. by iApply "HΦ".
  Qed.

  Lemma read_young_field a state name :
    has_layout_loc a void* ->
    is_Some (index_of (sl_members struct_gc_generation) name) ->
    loc_in_bounds state (ly_size struct__gc_runtime_state) -∗
    reads_ptr (a ↦ val_of_loc state) ((young_expr a) at{struct_gc_generation} name)%E
      (young_field state name).
  Proof.
    intros Ha Hname. iIntros "#Hb !>" (Φ) "Ha HΦ".
    iPoseProof (read_young _ _ Ha with "Hb") as "#Hyoung".
    iPoseProof (young_bounds with "Hb") as "#Hy".
    set e := young_expr a. wp_bind. subst e.
    iApply ("Hyoung" with "Ha"). iIntros "Ha".
    iApply (wp_get_member _ _ _ struct_gc_generation name with "Hy");
      [apply val_to_of_loc|done|]. iNext. by iApply "HΦ".
  Qed.

  Definition signed_cell p n : iProp Σ :=
    (⌜has_layout_loc p (it_layout i32)⌝ ∗ ∃ v, ⌜val_to_Z v i32 = Some n⌝ ∗ p ↦ v)%I.

  Lemma wp_signed_cell P e p n (Φ : val -> iProp Σ) :
    reads_ptr P e p -∗ P -∗ signed_cell p n -∗
    (∀ v, ⌜val_to_Z v i32 = Some n⌝ -∗ P -∗ signed_cell p n -∗ Φ v) -∗
    WP (use{IntOp i32} e)%E {{ Φ }}.
  Proof.
    iIntros "#Hread HP [%Hl Hcell] Hnext". iDestruct "Hcell" as (v Hv) "Hcell". wp_bind.
    iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Hcell". rewrite (mem_cast_id_int _ _ _ Hv).
    iApply ("Hnext" with "[] HP [Hcell]"); first done.
    iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma wps_signed_cell P e p n u m s blocks Φ :
    val_to_Z u i32 = Some m ->
    reads_ptr P e p -∗ P -∗ signed_cell p n -∗
    (P -∗ signed_cell p m -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (e <-{IntOp i32} Val u; s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hu) "#Hread HP [%Hl Hcell] Hnext". iDestruct "Hcell" as (v Hv) "Hcell".
    wps_bind. iApply ("Hread" with "HP"). iIntros "HP".
    iPoseProof (forget_int _ _ _ _ Hl Hv with "Hcell") as "Hcell".
    iApply (wps_store _ _ _ (IntOp i32) with "Hcell"); first exact (val_to_Z_length _ _ _ Hu).
    iIntros (_) "Hcell". iApply ("Hnext" with "HP [Hcell]").
    iSplit; first done. iExists u. by iFrame.
  Qed.
End Fields.
