From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch BufferLayout BufferAccess.
From SnakeEyes.Examples.StringMutation Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition rewritten := Byte 65 ltac:(done).

Lemma rewrite_encoding : i2v 65 u8 = [MByte rewritten None].
Proof.
  rewrite /i2v /val_of_Z bool_decide_true; last done.
  rewrite bool_decide_false; last done. simpl. f_equal. f_equal. by apply byte_eq.
Qed.

Lemma proxy_layout :
  ly_size struct_forwarding_buffer = 24%nat ∧
  offset_of (sl_members struct_forwarding_buffer) "target" = Some 16%nat.
Proof. done. Qed.

Definition proxy_blocks view get (a b c d : loc) :=
  subst_stmt [("receiver",val_of_loc a);("view",val_of_loc b);("flags",val_of_loc c);
    ("target",val_of_loc d)] <$> f_code (impl_client_rewrite_buffer view get).

Section Proxy.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* The proxy borrows its target for this synchronous invocation. Its
     own header can remain with the caller for slot dispatch. *)
  Definition proxy_target h target :=
    (loc_in_bounds h 24 ∗ ⌜has_layout_loc (h +ₗ 16) void*⌝ ∗
      ∃ fraction, (h +ₗ 16) ↦{fraction} val_of_loc target)%I.

  Definition proxy_post a b c d Φ r :=
    (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|it_layout i32| ∗ d ↦|void*| ∗ Φ r)%I.

  Lemma wp_proxy_frame api view get h p v flags Φ :
    int_value v flags -> fntbl_entry api (impl_client_rewrite_buffer view get) -∗
    (∀ a b c d, ⌜has_layout_loc a void* ∧ has_layout_loc b void* ∧
      has_layout_loc c (it_layout i32)⌝ -∗ a ↦ val_of_loc h -∗ b ↦ val_of_loc p -∗ c ↦ v -∗
      d ↦|void*| -∗ WPs Goto "#0" {{ proxy_blocks view get a b c d, proxy_post a b c d Φ }}) -∗
    WP get_call api (h,p,v) {{ Φ }}.
  Proof.
    iIntros (Hv) "Hapi Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc h;val_of_loc p;v] with "Hapi").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length).
      constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? l1 ? Ha H1]; subst.
      inversion H1 as [|b ? l2 ? Hb H2]; subst.
      inversion H2 as [|c ? l3 ? Hc H3]; subst. inversion H3; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|d [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iDestruct "Hlocals" as "[Hd _]".
      iExists (proxy_post a b c d Φ). iSplitL.
      + by iApply ("Hbody" $! a b c d with "[] Ha Hb Hc Hd").
      + iIntros (u) "(Ha & Hb & Hc & Hd & HΦ)". by iFrame.
  Qed.

  Lemma wp_proxy_target a h target Φ :
    has_layout_loc a void* -> a ↦ val_of_loc h -∗ proxy_target h target -∗
    (a ↦ val_of_loc h -∗ proxy_target h target -∗ Φ (val_of_loc target)) -∗
    WP (use{PtrOp} ((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val a)))
      at{struct_forwarding_buffer} "target"))%E {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha (#Hh & %Hfield & (%frac & Htarget)) Hnext".
    wp_bind. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    wp_bind. iApply (wp_cast_loc _ _ _ _ (val_to_of_loc h)). iNext.
    wp_bind. iApply (wp_get_member _ _ h struct_forwarding_buffer with "Hh");
      [apply val_to_of_loc|by eexists|]. iNext.
    iApply (wp_deref with "Htarget");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Htarget". rewrite mem_cast_id_loc.
    iApply ("Hnext" with "Ha"). iFrame "Hh". iSplit; first done. iExists frac. done.
  Qed.

  Lemma wps_rewrite_byte data (old : byte) (tail : val) s Q Φ :
    data ↦ (MByte old None :: tail) -∗
    (data ↦ (MByte rewritten None :: tail) -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val data <-{IntOp u8} Val (i2v 65 u8); s) {{ Q, Φ }}.
  Proof.
    iIntros "Hdata Hnext". rewrite rewrite_encoding.
    iEval (rewrite heap_mapsto_cons) in "Hdata".
    iDestruct "Hdata" as "[Hbyte Htail]".
    iApply (wps_store _ _ _ (IntOp u8) with "[Hbyte]"); first done.
    { iExists [MByte old None]. iFrame. iSplit; first done. iPureIntro. by apply has_layout_loc_1. }
    iIntros (_) "Hbyte". iApply "Hnext".
    rewrite (heap_mapsto_cons _ _ tail). by iFrame.
  Qed.
End Proxy.
