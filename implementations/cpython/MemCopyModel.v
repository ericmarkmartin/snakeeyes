From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ByteFrame.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch.
From SnakeEyes.CPython Require Export ByteLoop.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* A Caesium model of a library call, separate from CPython extraction.
   Untyped byte operations retain poison and pointer provenance. *)
Definition raw_byte := UntypedOp (it_layout u8).

Definition memcpy_body : function := {|
  f_args := [("dest", void*); ("src", void*); ("n", it_layout u64)];
  f_local_vars := [("i", it_layout u64)];
  f_init := "init";
  f_code := (
    <[ "init" := "i" <-{IntOp u64} (i2v 0 u64); Goto "check" ]> $
    <[ "check" :=
      if{IntOp i32, None}: (use{IntOp u64} "i") <{IntOp u64,IntOp u64,i32} (use{IntOp u64} "n")
      then Goto "copy" else Goto "done" ]> $
    <[ "copy" :=
      byte_at "dest" "i" <-{raw_byte} use{raw_byte} (byte_at "src" "i");
      "i" <-{IntOp u64} (use{IntOp u64} "i") +{IntOp u64,IntOp u64} (i2v 1 u64);
      Goto "check" ]> $
    <[ "done" := Return (use{PtrOp} "dest") ]> $∅)%E
|}.

Definition memcpy_blocks (a b l k : loc) :=
  subst_stmt [("dest", val_of_loc a); ("src", val_of_loc b);
    ("n", val_of_loc l); ("i", val_of_loc k)] <$> f_code memcpy_body.

Section Access.
  Context `{!refinedcG Σ}.

  Lemma wps_copy_byte a b k dst src iv i q byte old s blocks Φ :
    has_layout_loc a void* -> has_layout_loc b void* ->
    has_layout_loc k (it_layout u64) -> val_to_Z iv u64 = Some i ->
    a ↦ val_of_loc dst -∗ b ↦ val_of_loc src -∗ k ↦ iv -∗
    byte_address dst i ↦ [old] -∗ byte_address src i ↦{q} [byte] -∗
    (a ↦ val_of_loc dst -∗ b ↦ val_of_loc src -∗ k ↦ iv -∗
       byte_address dst i ↦ [byte] -∗ byte_address src i ↦{q} [byte] -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (byte_at (Val a) (Val k) <-{raw_byte} use{raw_byte} (byte_at (Val b) (Val k)); s)
      {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hb Hk Hv) "Ha Hb Hk Hold Hbyte Hnext".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbyte") as "#Hs".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hold") as "#Hd".
    wps_bind. wp_bind.
    iApply (wp_byte_at _ _ _ _ _ _ Hb Hk Hv with "Hs Hb Hk"). iIntros "Hb Hk".
    iApply (wp_deref with "Hbyte");
      [by right|apply val_to_of_loc|by apply has_layout_loc_1|done|].
    iNext. iIntros (st) "Hbyte". wps_bind.
    iApply (wp_byte_at _ _ _ _ _ _ Ha Hk Hv with "Hd Ha Hk"). iIntros "Ha Hk".
    iAssert (byte_address dst i ↦|it_layout u8|)%I with "[Hold]" as "Hdst".
    { iExists [old]. iFrame. iSplit; first done. iPureIntro. by apply has_layout_loc_1. }
    iApply (wps_store _ _ _ raw_byte with "Hdst"); first done.
    iIntros (_) "Hdst". by iApply ("Hnext" with "Ha Hb Hk Hdst Hbyte").
  Qed.
End Access.

Section Loop.
  Context `{!refinedcG Σ}.

  Lemma wps_copy_check a b l k nv n iv i Φ :
    has_layout_loc l (it_layout u64) -> has_layout_loc k (it_layout u64) ->
    val_to_Z nv u64 = Some n -> val_to_Z iv u64 = Some i ->
    l ↦ nv -∗ k ↦ iv -∗
    (l ↦ nv -∗ k ↦ iv -∗ WPs (if bool_decide (i < n) then Goto "copy" else Goto "done")
      {{ memcpy_blocks a b l k, Φ }}) -∗
    WPs Goto "check" {{ memcpy_blocks a b l k, Φ }}.
  Proof.
    iIntros (Hl Hk Hn Hi) "Hl Hk Hnext". copy_jump.
    by iApply (wps_byte_bounds _ _ _ _ _ _ _ _ _ _ Hl Hk Hn Hi with "Hl Hk Hnext").
  Qed.

  Lemma wps_copy_loop a b l k dst src nv n q bytes old iv i (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    has_layout_loc l (it_layout u64) -> has_layout_loc k (it_layout u64) ->
    val_to_Z nv u64 = Some n -> val_to_Z iv u64 = Some i ->
    length old = length bytes -> i + Z.of_nat (length bytes) = n ->
    a ↦ val_of_loc dst -∗ b ↦ val_of_loc src -∗ l ↦ nv -∗ k ↦ iv -∗
    byte_address dst i ↦ old -∗ byte_address src i ↦{q} bytes -∗
    (a ↦ val_of_loc dst -∗ b ↦ val_of_loc src -∗ l ↦ nv -∗ k ↦|it_layout u64| -∗
      byte_address dst i ↦ bytes -∗ byte_address src i ↦{q} bytes -∗ Φ (val_of_loc dst)) -∗
    WPs Goto "check" {{ memcpy_blocks a b l k, Φ }}.
  Proof.
    intros Ha Hb Hl Hk Hn. revert old iv i.
    induction bytes as [|byte bytes IH]; intros old iv i Hi Hlength Htotal;
      iIntros "Ha Hb Hl Hk Hd Hs Hnext";
      iApply (wps_copy_check _ _ _ _ _ _ _ _ _ Hl Hk Hn Hi with "Hl Hk"); iIntros "Hl Hk".
    - destruct old; last discriminate. simpl in Htotal.
      rewrite bool_decide_false; last lia. copy_jump.
      wps_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
      by iApply ("Hnext" with "Ha Hb Hl Hk Hd Hs").
    - destruct old as [|first old]; first discriminate.
      simpl in Hlength, Htotal.
      rewrite bool_decide_true; last lia. copy_jump.
      iEval (rewrite heap_mapsto_cons) in "Hd".
      iEval (rewrite heap_mapsto_cons) in "Hs".
      iDestruct "Hd" as "[Hd Hdtail]". iDestruct "Hs" as "[Hs Hstail]".
      iApply (wps_copy_byte _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hk Hi with "Ha Hb Hk Hd Hs").
      iIntros "Ha Hb Hk Hd Hs".
      have Hinc : i + 1 ∈ u64.
      { have [Hi' _] := val_to_Z_in_range _ _ _ Hi.
        have [_ Hn'] := val_to_Z_in_range _ _ _ Hn. split; lia. }
      iApply (wps_copy_increment _ _ _ _ _ _ Hk Hi Hinc with "Hk"). iIntros (u Hu) "Hk".
      iEval (rewrite -byte_address_step) in "Hdtail".
      iEval (rewrite -byte_address_step) in "Hstail".
      iApply (IH old u (i + 1) Hu ltac:(lia) ltac:(lia)
        with "Ha Hb Hl Hk Hdtail Hstail").
      iIntros "Ha Hb Hl Hk Hdtail Hstail". iApply ("Hnext" with "Ha Hb Hl Hk [Hd Hdtail] [Hs Hstail]").
      all: rewrite (heap_mapsto_cons _ _ bytes) -byte_address_step; by iFrame.
  Qed.
End Loop.

Section Model.
  Context `{!refinedcG Σ}.

  (* The two nonempty spans must be disjoint by separation. A
     zero-length span just requires a valid pointer into an allocation. *)
  Theorem wp_memcpy_bytes api dst src nv q bytes old :
    length old = length bytes ->
    val_to_Z nv u64 = Some (Z.of_nat (length bytes)) ->
    fntbl_entry api memcpy_body -∗ dst ↦ old -∗ src ↦{q} bytes -∗
    WP Call (Val api) [Val dst; Val src; Val nv] {{ r,
      ⌜r = val_of_loc dst⌝ ∗ dst ↦ bytes ∗ src ↦{q} bytes }}.
  Proof.
    iIntros (Hlen Hn) "Hentry Hd Hs".
    iApply (wp_byte_frame memcpy_body api "dest" "src" "n" "i" void* dst (val_of_loc src) nv
      (Z.of_nat (length bytes)) _ with "Hentry"); [done|done|apply val_of_loc_n_length|done|].
    iIntros (a b l k Ha Hb Hl) "Ha Hb Hl Hk".
    copy_jump. iApply (wps_store _ _ _ (IntOp u64) with "Hk"); first done.
    iIntros (Hk) "Hk".
    iApply (wps_copy_loop a b l k dst src nv _ q bytes old (i2v 0 u64) 0 _ Ha Hb Hl Hk Hn
      ltac:(done) Hlen ltac:(lia) with "Ha Hb Hl Hk [Hd] [Hs]").
    - by rewrite /byte_address offset_loc_0.
    - by rewrite /byte_address offset_loc_0.
    - iIntros "Ha Hb Hl Hk Hd Hs". rewrite /byte_address !offset_loc_0. by iFrame.
  Qed.
End Model.
