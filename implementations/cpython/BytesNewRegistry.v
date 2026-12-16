From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Result Text Codecs.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import ASCIIMask Increment BytesNewFrame BytesNewRow
  BytesNewMemory BytesNewAllocate BytesNewStatics.

Local Open Scope Z_scope.

Section Registry.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable model : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Implicit Types (bs : list byte) (w : W).

  (* A registry decides how to name the pointer and account for the
     new root. The two cached paths may return an existing identity. *)
  Definition bytes_published bs w p :=
    (∃ x after, ⌜p.2 ≠ 0 ∧ copy_effect model Bytes (byte_val <$> bs) w (Returned x) after ∧
       buffer model Bytes after x = Some (byte_val <$> bs)⌝ ∗ owned p x ∗ runtime after None)%I.

  Definition bytes_rejected bs w :=
    (∃ err after, ⌜copy_effect model Bytes (byte_val <$> bs) w (Raised err) after⌝ ∗
      runtime after (Some err))%I.

  Definition bytes_install d bs w refs :=
    (∀ p, bytes_record token d p (length bs) -∗ (p +ₗ 32) ↦ scan_bytes bs -∗
      low_count (bn_type d) (incremented refs) ==∗ bytes_published bs w p)%I.

  Definition bytes_prepare d bs w :=
    match bs with
    | [] => (|==> bytes_published [] w (bytes_empty (bn_runtime d)))
    | [b] => (|==> bytes_published [b] w (bytes_char (bn_runtime d) b))
    | _ =>
        bytes_bounds token (length bs) ∗ ∃ refs, low_count (bn_type d) refs ∗
          bytes_paths d (length bs)
            (low_count (bn_type d) refs ==∗ bytes_rejected bs w) (bytes_install d bs w refs)
    end%I.

  Definition bytes_registry d :=
    (□ ∀ bs w, ⌜Z.of_nat (length bs) ∈ i64⌝ -∗ runtime w None -∗ bytes_prepare d bs w)%I.

  Lemma bytes_published_post bs w p :
    bytes_published bs w p -∗
    object_post runtime owned (input_call model (CopyBytes Bytes) (byte_val <$> bs) w)
      (val_of_loc p).
  Proof.
    iIntros "(%x & %after & %H & Howned & Hrt)".
    destruct H as [Hnz [Heffect Hdata]].
    iExists (Returned x), after. iSplit; first done. iFrame "Hrt".
    iExists p. iFrame "Howned". by rewrite val_to_of_loc.
  Qed.

  Lemma bytes_rejected_post bs w r :
    val_to_loc r = Some NULL_loc -> bytes_rejected bs w -∗
    object_post runtime owned (input_call model (CopyBytes Bytes) (byte_val <$> bs) w) r.
  Proof.
    iIntros (Hr) "(%err & %after & %Heffect & Hrt)".
    iExists (Raised err), after. iSplit; first done. by iFrame "Hrt".
  Qed.
End Registry.
