From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import Payload IntegerCell UCS4Input UnicodeUnit UnicodeRegisters
  UnicodeClass UnicodeJoinProbe UnicodeJoinSource UnicodeJoinText UnicodeLocalRead
  UnicodeNativeRead UnicodeSliceLoan UnicodeASCIIFrame.
Require SnakeEyes.CPython.UnicodeReadCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition uca_load e (f : var_name -> loc) :=
  unicode_local_at (uca_read e) (f "kind") (f "data") (use{IntOp i64} (Val (f "i")))%E.

Section Left.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc).

  Definition uca_side f p x :=
    unicode_registers_at (f "kind") (f "data") (class_kind (ui_class x)) (ui_payload p x).

  Definition uca_end p x :=
    let width := class_width (ui_class x) in
    (source_at (ui_payload p x) width (ui_count x) ↦{ui_share x} native_units width [0])%I.

  (* The wide loop can read at index length before consulting the
     C string. Lend the trailing unit with the payload for this read. *)
  Lemma uca_terminated_read api p x s :
    uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) ->
    fntbl_entry api UnicodeReadCode.impl_PyUnicode_READ -∗
    unicode_indexed api p x (s ++ [0]) (uj_source p x ∗ uca_end p x).
  Proof.
    iIntros ([Hn [Hfit Hraw]] Hlayout). iIntros "#Hfn !>" (kv iv i c Hkv Hiv Hi Hlookup).
    iApply (uj_access _
      (ui_payload p x ↦{ui_share x} native_units (class_width (ui_class x)) (s ++ [0]))
      with "[] []").
    - rewrite native_split /uca_end Hn /uj_source Hraw.
      iIntros "!> [(%Hshape & Hlen & Hstate & Hfields & Hdata) Hend]".
      iFrame "Hdata Hend". iIntros "[Hdata Hend]". by iFrame.
    - iApply (read_native_fetch _ _ _ _ _ _ _ _ _ Hlayout Hkv Hiv Hi Hlookup with "Hfn").
      apply Forall_app. split; first by apply uj_representable.
      constructor; last done. by destruct (ui_class x).
  Qed.

  Lemma read_uca_index j i :
    ⊢ reads_size (integer_field j i64 i) (use{IntOp i64} (Val j))%E i.
  Proof.
    iIntros "!>" (Φ) "Hi Hnext". iApply (wp_read_integer with "Hi").
    iIntros (v Hv) "Hi". by iApply ("Hnext" with "[] Hi").
  Qed.

  Lemma read_uca_load e f p x s i c :
    0 ≤ i -> (s ++ [0]) !! Z.to_nat i = Some c ->
    unicode_indexed (uca_read e) p x (s ++ [0]) (uj_source p x ∗ uca_end p x) -∗
    uj_value (uca_side f p x ∗ (uj_source p x ∗ uca_end p x) ∗ integer_field (f "i") i64 i)
      (uca_load e f) u32 c.
  Proof.
    iIntros (Hi Hlookup) "#Hread".
    iApply (unicode_fetch_local _ _ _ _ _ _ _ _ _ _ _ Hi Hlookup with "Hread []").
    iApply read_uca_index.
  Qed.
End Left.
