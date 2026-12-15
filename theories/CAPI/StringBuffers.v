From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringBuffers.
From SnakeEyes.Iris Require Import Contract StringBuffers.
From SnakeEyes.CAPI Require Import Unary Binary Ternary CString Binding Status.
Require SnakeEyes.CAPI.SliceIndices.

Definition missing v := val_to_loc v = Some NULL_loc.
Definition terminated (bytes : list byte) : val :=
  (λ b, MByte b None) <$> (bytes ++ [byte0]).

Section Loans.
  Context `{!refinedcG Σ}.

  Definition size_out p saved written : iProp Σ :=
    match saved with
    | None => ⌜p = NULL_loc ∧ written = None⌝%I
    | Some old => SliceIndices.output p old written
    end.

  Definition pointer_out (p : loc) (saved written : option val) : iProp Σ :=
    match saved with
    | None => ⌜p = NULL_loc ∧ written = None⌝%I
    | Some old =>
        let data := default old written in
        (⌜has_layout_loc p void* ∧ has_layout_val data void*⌝ ∗ p ↦ data)%I
    end.

  Definition read_loan (k : loc) data v restore : iProp Σ :=
    (⌜val_to_loc v = Some k⌝ ∗ terminated_loan restore (λ _, True%type) data v)%I.

  Definition mutable_loan (k : loc) data v (restore : text -> iProp Σ) : iProp Σ :=
    (∃ bytes, ⌜val_to_loc v = Some k ∧ k.2 ≠ 0 ∧ byte_val <$> bytes = data⌝ ∗
      k ↦ terminated bytes ∗
      (∀ changed, ⌜length changed = length bytes⌝ -∗ k ↦ terminated changed -∗
         |==> restore (byte_val <$> changed)))%I.

  Lemma read_close k data v restore : read_loan k data v restore -∗ restore.
  Proof.
    iIntros "[_ H]". iDestruct "H" as (p bs frac H) "[Hbytes Hclose]".
    iApply ("Hclose" with "Hbytes").
  Qed.

  (* Reading position zero is defined even on the empty buffer. *)
  Lemma read_first k data v restore :
    read_loan k data v restore -∗
    ∃ b frac, ⌜val_to_loc v = Some k ∧ byte_val b = hd 0 data⌝ ∗
      k ↦{frac} [MByte b None] ∗ (k ↦{frac} [MByte b None] -∗ restore).
  Proof.
    iIntros "[%Hk H]".
    iDestruct "H" as (p bytes frac [Hv [_ [_ [Hbytes _]]]]) "[Hbytes Hclose]".
    have -> : p = k by congruence.
    have Hhead : ∃ b rest, bytes ++ [byte0] = b :: rest ∧ byte_val b = hd 0 data.
    { rewrite -Hbytes. destruct bytes as [|b rest].
      - exists byte0, []. done.
      - exists b, (rest ++ [byte0]). done. }
    destruct Hhead as (b & rest & Heq & Hfirst).
    rewrite Heq fmap_cons heap_mapsto_cons. iDestruct "Hbytes" as "[Hb Hrest]".
    iExists b, frac. iFrame. iSplit; first done.
    iIntros "Hb". iApply "Hclose". iFrame.
  Qed.

  Lemma write_first k c data v restore :
    mutable_loan k (c :: data) v restore -∗
    ⌜val_to_loc v = Some k⌝ ∗ k ↦|it_layout u8| ∗
    (k ↦ i2v 0 u8 -∗ |==> restore (0 :: data)).
  Proof.
    iDestruct 1 as (bytes [Hv [_ Hbytes]]) "[Hbytes Hclose]".
    destruct bytes as [|b rest]; first done. rewrite fmap_cons in Hbytes.
    injection Hbytes as _ <-. rewrite /terminated /= heap_mapsto_cons.
    iDestruct "Hbytes" as "[Hb Hrest]". iSplit; first done. iSplitL "Hb".
    { iExists [MByte b None]. iFrame. iSplit; first done.
      iPureIntro. apply has_layout_loc_1. done. }
    iIntros "Hz". iApply ("Hclose" $! (byte0 :: rest) with "[] [Hz Hrest]"); first done.
    have Hzero : i2v 0 u8 = [MByte byte0 None] by cbv; do 2 f_equal; apply byte_eq.
    rewrite /= heap_mapsto_cons Hzero. by iFrame.
  Qed.
End Loans.

Section Buffers.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver exclusive : loc -> O -> iProp Σ.

  Definition bytes_api api :=
    bytes_spec model runtime receiver read_loan missing (projected_binding (call_ptr api) id).

  Definition array_api api :=
    array_spec model runtime receiver read_loan (projected_binding (call_ptr api) id).

  Definition mutable_api api :=
    mutable_spec model runtime exclusive mutable_loan (projected_binding (call_ptr api) id).

  Definition utf8_api api :=
    utf8_spec model runtime receiver read_loan missing size_out
      (projected_binding (λ a : loc * loc, call_pair api a.1 a.2) id).

  Definition bytes_size_api api :=
    bytes_size_spec model runtime receiver read_loan size_out pointer_out
      (int_binding status_code (λ a : loc * loc * loc,
        call_three api a.1.1 (val_of_loc a.1.2) a.2)).

  Lemma restore_borrow out after v :
    borrowed runtime read_loan missing out after v -∗ runtime after (pending_error out).
  Proof.
    destruct out as [[k data]|e]; first by iApply read_close.
    iIntros "[_ $]".
  Qed.
End Buffers.
