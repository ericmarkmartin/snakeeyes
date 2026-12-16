From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Codecs StringBuffers.
From SnakeEyes.CAPI Require Import Unary StringBuffers.
From SnakeEyes.CPython Require Import Fields Payload BytePrefix BytesLoan ByteArrayViewCode
  ByteArrayView.

Local Open Scope Z_scope.

Section Views.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver exclusive : loc -> O -> iProp Σ.

  Definition bytearray_entries api get empty size :=
    (fntbl_entry api (impl_PyByteArray_AsString get) ∗
      fntbl_entry get (impl_PyByteArray_AS_STRING empty size) ∗ fntbl_entry size impl_Py_SIZE)%I.

  Definition bytearray_row empty p q k data :=
    (var_size p (character_count data) ∗ array_route p q (character_count data) k empty)%I.

  Definition bytearray_reader empty :=
    (□ ∀ p x w data err, ⌜buffer (codecs model) ByteArray w x = Some data⌝ -∗
      receiver p x -∗ runtime w err -∗
      ∃ k q bs frac, ⌜location model ArrayView w x = Some k ∧ byte_val <$> bs = data ∧
        (frac ≤ 1)%Qp⌝ ∗ bytearray_row empty p q k data ∗ k ↦{frac} terminated bs ∗
        (bytearray_row empty p q k data -∗ receiver p x ∗
          (k ↦{frac} terminated bs -∗ runtime w err)))%I.

  (* The writer controls the complete block including the terminator.
     Only equal-length changes need to be committed at this address. *)
  Definition bytearray_writer empty :=
    (□ ∀ p x w data err, ⌜buffer (codecs model) ByteArray w x = Some data ∧ data ≠ []⌝ -∗
      exclusive p x -∗ runtime w err -∗
      ∃ k q bs, ⌜location model ArrayView w x = Some k ∧ byte_val <$> bs = data⌝ ∗
        bytearray_row empty p q k data ∗ k ↦ terminated bs ∗
        (bytearray_row empty p q k data -∗ ∀ changed, ⌜length changed = length bs⌝ -∗
          k ↦ terminated changed ==∗ ∃ after,
            ⌜commit model x (byte_val <$> changed) w after ∧
              array_view model after x k (byte_val <$> changed)⌝ ∗
            exclusive p x ∗ runtime after err))%I.

  Lemma read_bytearray_row api get empty size p q k data :
    bytearray_entries api get empty size -∗
    reads_ptr (bytearray_row empty p q k data) (call_ptr api p) k.
  Proof.
    iIntros "(Hfn & Hget & Hsize)".
    iApply (read_PyByteArray_AsString with "Hfn Hget").
    by iApply (read_Py_SIZE with "Hsize").
  Qed.

  Theorem wp_PyByteArray_AsString api get empty size :
    bytearray_entries api get empty size -∗ bytearray_reader empty -∗
    array_api model runtime receiver api.
  Proof.
    iIntros "#Hentries #Hopen !>" (p x w data err Hdata) "Hp Hw".
    iDestruct ("Hopen" with "[//] Hp Hw") as (k q bs frac (Hloc & <- & Hfrac)) "(Hrow & Hbytes & Hclose)".
    iPoseProof (read_bytearray_row _ _ _ _ p q k (byte_val <$> bs) with "Hentries") as "#Hread".
    iApply ("Hread" with "Hrow"). iIntros "Hrow".
    iDestruct ("Hclose" with "Hrow") as "[$ Hclose]". iExists k. iSplit; first done.
    by iApply (lend_bytes _ _ _ _ Hfrac with "Hbytes Hclose").
  Qed.

  Theorem wp_PyByteArray_AsString_mutable api get empty size :
    bytearray_entries api get empty size -∗ bytearray_writer empty -∗
    mutable_api model runtime exclusive api.
  Proof.
    iIntros "#Hentries #Hopen !>" (p x w data err Hdata) "Hp Hw".
    iDestruct ("Hopen" with "[//] Hp Hw") as (k q bs [Hloc <-]) "(Hrow & Hbytes & Hclose)".
    iPoseProof (read_bytearray_row _ _ _ _ p q k (byte_val <$> bs) with "Hentries") as "#Hread".
    iApply ("Hread" with "Hrow"). iIntros "Hrow".
    iDestruct (bytes_address with "Hbytes") as %Hnz.
    iExists k. iSplit; first by iPureIntro; split; [apply Hdata|done]. iExists bs. iFrame "Hbytes".
    iSplit; first by rewrite val_to_of_loc.
    iIntros (changed Hlen) "Hbytes".
    iMod ("Hclose" with "Hrow [//] Hbytes") as (after [Hcommit Hview]) "[Hp Hw]".
    iModIntro. iExists after. iFrame "Hp Hw". iPureIntro. rewrite /updated !length_fmap. done.
  Qed.
End Views.
