From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Objects BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReserveHeap InitReserve
  ByteArrayHeap ByteArrayAcquire ByteArrayNewFrame ByteArrayNewHeader ByteArrayNewReserve
  ByteArrayCopyTable ByteArrayConcatFrame ByteArrayConcat ByteArrayConcatReserve
  ByteArrayConcatBuffer ByteArrayConcatPair ByteArrayConcatKnown ByteArrayConcatGet
  ByteArrayConcatLength ByteArrayConcatViews ByteArrayConcatProxy ByteArrayConcatLinked.
From SnakeEyes.Examples.StringMutation Require Import Code RewriteSlot.

Local Open Scope Z_scope.

Section Reentry.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : array_get_link.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation result := (ac_result token env c pool t interp cls mt).
  Local Notation state := (ac_state d γ κ ptr outside f).
  Local Notation owner := (ac_owner d γ ptr).
  Local Notation bytes := (ac_bytes d).
  Implicit Types (xs : list byte) (yes no : iProp Σ).

  Definition ac_changed e proxy h x xs w :=
    (owner h x ∗ state w ∗ ac_proxy f e proxy h ∗ bytes x 1 (rewritten :: xs))%I.

  Lemma ac_proxy_visits e s proxy h x old xs w yes no :
    array_length d x = Z.of_nat (length (old :: xs)) ->
    ac_buffer_code d f e -∗ ac_proxy f e proxy h -∗ owner h x -∗ state w -∗
    bytes x 1 (old :: xs) -∗ ac_unused (ac_va s) -∗ ac_unused (ac_vb s) -∗
    (ac_views e s (rewritten :: xs) (rewritten :: xs) (ac_changed e proxy h x xs w) -∗ yes) -∗
    ac_visits e s h proxy yes no.
  Proof.
    iIntros (Hn) "#Hcode Hproxy [Hh Hroot] Hw Hbytes Hleft Hright Hnext".
    iDestruct "Hh" as "[%Hx Hreceiver]".
    iApply (ac_buffer_get with "Hcode [$Hreceiver] Hw Hleft"); first done.
    iIntros "Hh Hw Hleft".
    iPoseProof (wp_ac_proxy with "Hcode Hproxy Hh Hw Hbytes Hright") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r)
      "(%Hr & Hproxy & Hh & Hw & Hright & Hbytes)".
    iExists 0. iSplit; first done. iApply "Hnext".
    iAssert (ac_ordered (root γ x) (root γ x) (root γ x)) with "[Hroot]" as "Hroots".
    { iSplitL "Hroot"; first done. iIntros "Hroot". iSplitL "Hroot"; first done. by iIntros "$". }
    iDestruct "Hbytes" as "[Hxs Hys]".
    iApply (ac_two_views d γ κ ptr outside f e s x x (1/2)%Qp (1/2)%Qp
      (rewritten :: xs) (rewritten :: xs) w with "Hcode Hroots Hw Hleft Hright Hxs Hys");
      [done|done|done|done|].
    iIntros "Hroot Hw Hxs Hys". iFrame "Hh Hroot Hw Hproxy". by iSplitL "Hxs".
  Qed.

  (* The callback runs between the two exports. Both descriptors point
     into the same storage. Each copy sees the new first byte, and the
     mutation also survives a later allocation failure. *)
  Theorem wp_array_concat_reentrant client api e a r u proxy h x old xs w pool_state :
    array_length d x = Z.of_nat (length (old :: xs)) ->
    fntbl_entry client (impl_client_array_concat api) -∗
    fntbl_entry api (ac_body e) -∗ ac_services d f token env c pool e a r u -∗
    ac_proxy f e proxy h -∗ owner h x -∗ state w -∗ bytes x 1 (old :: xs) -∗
    array_inventory a r -∗ heap pool_state None -∗
    WP call_pair client h proxy {{ result a r (ac_changed e proxy h x xs w)
      pool_state (rewritten :: xs) (rewritten :: xs) }}.
  Proof.
    iIntros (Hn) "Hclient Hfn ([%Hrt [%Hcopy %Hoom]] & Hio & Htables & Hoom)
      Hproxy Howner Hw Hbytes Hclass Hpool".
    iPoseProof (read_array_tables with "Htables") as "Hcalls".
    iApply (wp_client_array_concat token with "Hclient Hfn"). iIntros (s) "Hleft Hright".
    iApply (ac_proxy_visits with "Hio Hproxy Howner Hw Hbytes Hleft Hright"); first done.
    iIntros "Hviews".
    by iApply (ac_reserve_both with "Hcalls Hoom Hclass Hpool Hviews").
  Qed.
End Reentry.
