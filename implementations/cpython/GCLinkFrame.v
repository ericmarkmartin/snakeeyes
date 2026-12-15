From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields GCLinks GCTrackFrame GCAllocCode GCAllocFrame
  GCLinkFields GCScheduling.

Local Open Scope string_scope.

Definition link_body c e :=
  impl__PyObject_GC_Link (pending_error e) (get_thread c) (as_gc c) (schedule_gc e) (load_collecting e).

Definition link_blocks c e (a h b s : loc) :=
  subst_stmt [("op", val_of_loc a); ("gc", val_of_loc h);
    ("tstate", val_of_loc b); ("gcstate", val_of_loc s)] <$> f_code (link_body c e).

Ltac link_jump :=
  iApply wps_goto;
    [rewrite /link_blocks lookup_fmap /link_body; cbn [impl__PyObject_GC_Link f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition link_entries a c e : iProp Σ :=
    (fntbl_entry (link_gc a) (link_body c e) ∗
     fntbl_entry (get_thread c) (impl__PyThreadState_GET (thread_tls c)) ∗
     fntbl_entry (as_gc c) impl__Py_AS_GC)%I.

  Definition link_post a h b s (Φ : val -> iProp Σ) v : iProp Σ :=
    (a ↦|void*| ∗ h ↦|void*| ∗ b ↦|void*| ∗ s ↦|void*| ∗ Φ v)%I.

  Lemma wp_link_frame c e api p (Φ : val -> iProp Σ) :
    fntbl_entry api (link_body c e) -∗
    (∀ a h b s, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc p -∗
       h ↦|void*| -∗ b ↦|void*| -∗ s ↦|void*| -∗
       WPs Goto "#0" {{ link_blocks c e a h b s, link_post a h b s Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hapi Hnext".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|h [|b [|s [|? ?]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hh & Hb & Hs & _)".
      iExists (link_post a h b s Φ). iSplitL.
      + by iApply ("Hnext" with "[] Ha Hh Hb Hs").
      + iIntros (v) "(Ha & Hh & Hb & Hs & Hpost)". by iFrame.
  Qed.

  Lemma wps_clear_link h p d s blocks Φ :
    has_layout_loc h void* -> loc_in_bounds p 16 -∗
    h ↦ val_of_loc p -∗ link_address p d ↦|void*| -∗
    (h ↦ val_of_loc p -∗ link_cell p d (Numeric 0) -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (((!{PtrOp} (Val h)) at{struct_gc_head} (link_field d)) <-{IntOp u64}
          UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 0 i32); s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hh) "#Hb Hh Hspace Hnext". wps_bind.
    iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext.
    wps_bind. wp_bind. iApply (wp_ptr_local _ _ _ Hh with "Hh"). iIntros "Hh".
    iApply (wp_get_member _ _ _ struct_gc_head (link_field d) with "Hb");
      [apply val_to_of_loc|by destruct d; eexists|].
    iNext. iApply (wps_store _ _ _ (IntOp u64) with "Hspace"); first done.
    iIntros (Hl) "Hcell". iApply ("Hnext" with "Hh [Hcell]").
    iFrame "Hb". iSplit; first done. iExists (i2v 0 u64). by iFrame.
  Qed.
End Frame.

Lemma link_address_next p : link_address p NextLink = p.
Proof. change (p +ₗ 0 = p). apply shift_loc_0. Qed.

Lemma link_address_previous p : link_address p PreviousLink = p +ₗ 8.
Proof. done. Qed.
