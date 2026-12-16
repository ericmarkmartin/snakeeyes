From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import ByteArrayHeap ByteArrayRuntime ByteArrayAcquire
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatGet ByteArrayConcatExport
  ByteArrayConcatBuffer ByteArrayConcatPair ByteArrayConcatViews ByteArrayConcatKnown ByteArrayConcatProxy.
From SnakeEyes.Examples.StringMutation Require Import RewriteSlot.

Local Open Scope Z_scope.

Definition ac_select (proxy h : loc) (forward : bool) := if forward then proxy else h.
Definition ac_rewrite (forward : bool) (old : byte) := if forward then rewritten else old.

Section Choice.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : array_get_link.
  Local Notation state := (ac_state d γ κ ptr outside f).
  Local Notation receiver := (array_receiver d γ ptr).
  Local Notation bytes := (ac_bytes d).
  Implicit Types (xs : list byte) (yes no : iProp Σ).

  Lemma ac_issue_choice e proxy h x forward old xs w p yes no :
    ac_buffer_code d f e -∗ ac_proxy f e proxy h -∗ receiver h x -∗ state w -∗
    bytes x 1 (old :: xs) -∗ ac_unused p -∗
    (ac_proxy f e proxy h -∗ receiver h x -∗ state w -∗
      bytes x 1 (ac_rewrite forward old :: xs) -∗ ac_export d γ κ ptr p x -∗ yes) -∗
    ac_acquire e (ac_select proxy h forward) p yes no.
  Proof.
    iIntros "#Hcode Hproxy Hh Hw Hbytes Hp Hnext". destruct forward.
    - iPoseProof (wp_ac_proxy with "Hcode Hproxy Hh Hw Hbytes Hp") as "Hcall".
      iApply (wp_wand with "Hcall").
      iIntros (r) "(%Hr & Hproxy & Hh & Hw & Hp & Hbytes)".
      iExists 0. iSplit; first done. by iApply ("Hnext" with "Hproxy Hh Hw Hbytes Hp").
    - iApply (ac_buffer_get with "Hcode Hh Hw Hp"). iIntros "Hh Hw Hp".
      by iApply ("Hnext" with "Hproxy Hh Hw Hbytes Hp").
  Qed.

  Definition ac_target e proxy h x old xs w :=
    (ac_owner d γ ptr h x ∗ state w ∗ ac_proxy f e proxy h ∗ bytes x 1 (old :: xs))%I.

  (* The first request can itself be forwarded. Keep write permission
     through the second request, then divide it between the two copies. *)
  Lemma ac_visit_choices e s proxy h x a b old xs w yes no :
    let first := ac_rewrite b (ac_rewrite a old) in
    array_length d x = Z.of_nat (length (old :: xs)) ->
    ac_buffer_code d f e -∗ ac_target e proxy h x old xs w -∗
    ac_unused (ac_va s) -∗ ac_unused (ac_vb s) -∗
    (ac_views e s (first :: xs) (first :: xs) (ac_target e proxy h x first xs w) -∗ yes) -∗
    ac_visits e s (ac_select proxy h a) (ac_select proxy h b) yes no.
  Proof.
    intros first Hn.
    iIntros "#Hcode ((Hh & Hroot) & Hw & Hproxy & Hbytes) Hleft Hright Hnext".
    iApply (ac_issue_choice with "Hcode Hproxy Hh Hw Hbytes Hleft").
    iIntros "Hproxy Hh Hw Hbytes Hleft".
    iApply (ac_issue_choice with "Hcode Hproxy Hh Hw Hbytes Hright").
    iIntros "Hproxy Hh Hw Hbytes Hright".
    iDestruct "Hh" as "[%Hx Hreceiver]". iApply "Hnext".
    iAssert (ac_ordered (root γ x) (root γ x) (root γ x)) with "[Hroot]" as "Hroots".
    { iSplitL "Hroot"; first done. iIntros "Hroot". iSplitL "Hroot"; first done. by iIntros "$". }
    iDestruct "Hbytes" as "[Hxs Hys]".
    iApply (ac_two_views d γ κ ptr outside f e s x x (1/2)%Qp (1/2)%Qp
      (first :: xs) (first :: xs) w with "Hcode Hroots Hw Hleft Hright Hxs Hys");
      [done|done|done|done|].
    iIntros "Hroot Hw Hxs Hys". iFrame "Hreceiver Hroot Hw Hproxy".
    iSplit; first done. by iSplitL "Hxs".
  Qed.
End Choice.
