From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch.
From SnakeEyes.CPython Require Import MemCopyModel.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* A same-allocation model of libc memmove. As in memcpy_body each byte
   operation carries the source provenance. Choose a direction before
   touching the spans so unread bytes are never overwritten. *)
Definition memmove_body : function := {|
  f_args := [("dest", void*); ("src", void*); ("n", it_layout u64)];
  f_local_vars := [("i", it_layout u64)];
  f_init := "direction";
  f_code := (
    <[ "direction" :=
      if{IntOp i32, None}: (use{PtrOp} "dest") <{PtrOp,PtrOp,i32} (use{PtrOp} "src")
      then Goto "left" else Goto "right" ]> $
    <[ "left" := "i" <-{IntOp u64} (i2v 0 u64); Goto "ascending" ]> $
    <[ "ascending" :=
      if{IntOp i32, None}: (use{IntOp u64} "i") <{IntOp u64,IntOp u64,i32} (use{IntOp u64} "n")
      then Goto "next" else Goto "done" ]> $
    <[ "next" :=
      byte_at "dest" "i" <-{raw_byte} use{raw_byte} (byte_at "src" "i");
      "i" <-{IntOp u64} (use{IntOp u64} "i") +{IntOp u64,IntOp u64} (i2v 1 u64);
      Goto "ascending" ]> $
    <[ "right" := "i" <-{IntOp u64} (use{IntOp u64} "n"); Goto "descending" ]> $
    <[ "descending" :=
      if{IntOp u64, None}: use{IntOp u64} "i"
      then Goto "previous" else Goto "done" ]> $
    <[ "previous" :=
      "i" <-{IntOp u64} (use{IntOp u64} "i") -{IntOp u64,IntOp u64} (i2v 1 u64);
      byte_at "dest" "i" <-{raw_byte} use{raw_byte} (byte_at "src" "i");
      Goto "descending" ]> $
    <[ "done" := Return (use{PtrOp} "dest") ]> $∅)%E
|}.

Definition memmove_blocks (a b l k : loc) :=
  subst_stmt [("dest", val_of_loc a); ("src", val_of_loc b);
    ("n", val_of_loc l); ("i", val_of_loc k)] <$> f_code memmove_body.

Ltac move_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Steps.
  Context `{!refinedcG Σ}.

  Lemma wps_direction a b l k dst src Φ :
    has_layout_loc a void* -> has_layout_loc b void* -> dst.1 = src.1 ->
    loc_in_bounds dst 0 -∗ loc_in_bounds src 0 -∗
    a ↦ val_of_loc dst -∗ b ↦ val_of_loc src -∗
    (alloc_alive_loc dst ∧
     (a ↦ val_of_loc dst -∗ b ↦ val_of_loc src -∗
      WPs Goto (if bool_decide (dst.2 < src.2) then "left" else "right")
        {{ memmove_blocks a b l k, Φ }})) -∗
    WPs Goto "direction" {{ memmove_blocks a b l k, Φ }}.
  Proof.
    iIntros (Ha Hb Hprov) "#Hd #Hs Ha Hb Hnext".
    move_jump. wps_bind. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    set vd := val_of_loc dst. wp_bind. subst vd.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_relop _ _ _ _ _ dst src (bool_decide (dst.2 < src.2)) i32 with "Hd Hs");
      [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool|by rewrite bool_decide_true|].
    iSplit. { iDestruct "Hnext" as "[$ _]". }
    iSplit. { iApply (alloc_alive_loc_mono _ _ Hprov). iDestruct "Hnext" as "[$ _]". }
    iNext. iDestruct "Hnext" as "[_ Hnext]".
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (dst.2 < src.2)); by iApply ("Hnext" with "Ha Hb").
  Qed.

  Lemma wps_copy_decrement blocks k iv i s Φ :
    has_layout_loc k (it_layout u64) -> val_to_Z iv u64 = Some i -> 0 < i ->
    k ↦ iv -∗ (∀ v, ⌜val_to_Z v u64 = Some (i - 1)%Z⌝ -∗ k ↦ v -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (Val k <-{IntOp u64} (use{IntOp u64} (Val k)) -{IntOp u64,IntOp u64} (i2v 1 u64); s)
      {{ blocks, Φ }}.
  Proof.
    iIntros (Hk Hi Hpos) "Hk Hnext". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hk Hi with "Hk"). iIntros "Hk".
    iApply (wp_int_arithop _ _ _ _ i 1 (i - 1)); [done|done|done| |].
    { have [_ Hmax] := val_to_Z_in_range _ _ _ Hi. split; [change (0 ≤ i - 1)|]; lia. }
    iIntros (r Hr). iNext. have Hval := val_to_of_Z _ _ _ _ Hr.
    iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
    iApply (wps_store _ _ _ (IntOp u64) with "Hk"); first exact (val_to_Z_length _ _ _ Hval).
    iIntros (_) "Hk". by iApply ("Hnext" with "[] Hk").
  Qed.
End Steps.
