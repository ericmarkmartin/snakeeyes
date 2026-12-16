From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Ternary PointerArray.
From SnakeEyes.CPython Require Import Fields SequenceCheck ReferenceWrappers ReleaseCode ListSetWrite
  TupleArrayFrame TupleUnique TupleSetFrame TupleSet TuplePrivate.

Local Open Scope Z_scope.

Section Fill.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable effects : sequence_effects Id loc.
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation building := (private_tuple γ ptr outside effects).
  Implicit Types (slots : list (option Id)) (x y : Id).

  (* The displaced reference remains owned until it reaches Py_XDECREF.
     This covers replacement by another reference to the same object. *)
  Theorem wp_tuple_replace e api x slots iv i old y flags (Φ : val -> iProp Σ) :
    val_to_Z iv i64 = Some i -> at_index slots i = Some old ->
    feature flags (1 ≪ 26) = true ->
    tuple_set_entries e api -∗ type_flags (ptr cls) flags -∗ building x slots -∗ root γ y -∗
    (type_flags (ptr cls) flags -∗ building x (replace_at slots i (Some y)) -∗ previous_root γ old -∗
      WP call_ptr (ts_xdec e) (tuple_slot ptr old) {{ _, Φ (i2v 0 i32) }}) -∗
    WP call_three api (ptr x) iv (ptr y) {{ Φ }}.
  Proof.
    iIntros (Hv Hslot Hflag) "Hfn Hflags Hb Hy Hnext".
    iDestruct "Hb" as "(%Hout & #Hbound & Hlo & Hhi & Htype & Hsize & Hsat & Harray & Hroots)".
    iApply (wp_PyTuple_SetItem e api (ptr x) (ptr cls) flags 1 (tuple_slot ptr <$> slots)
      _ _ _ _ Hv with "Hfn [$Htype $Hflags $Hlo $Hhi]").
    rewrite /tuple_attempt Hflag length_fmap at_index_fmap Hslot.
    iFrame "Hsize Hbound Harray".
    iIntros "(Htype & Hflags & Hlo & Hhi) Hsize Harray".
    iDestruct (transfer_slot_root γ _ _ _ y Hslot with "Hy Hroots") as "[Hold Hroots]".
    iApply ("Hnext" with "Hflags [-Hold] Hold").
    have Hlen := replace_at_length _ _ (Some y) _ Hslot.
    rewrite /private_tuple replace_at_fmap Hlen. iFrame "Hbound Hlo Hhi Htype Hsize Hsat Hroots". by iFrame.
  Qed.

  Definition tuple_fill_entries e api :=
    (tuple_set_entries e api ∗ ∃ dec, fntbl_entry (ts_xdec e) (impl_Py_XDECREF dec))%I.

  (* A hole contains the exact NULL written by PyTuple_New. No non-null
     decrement or finalizer can occur on this path. *)
  Theorem wp_tuple_fill e api x slots iv i y flags :
    val_to_Z iv i64 = Some i -> at_index slots i = Some None ->
    feature flags (1 ≪ 26) = true ->
    tuple_fill_entries e api -∗ type_flags (ptr cls) flags -∗ building x slots -∗ root γ y -∗
    WP call_three api (ptr x) iv (ptr y) {{ v, ⌜v = i2v 0 i32⌝ ∗ type_flags (ptr cls) flags ∗
      building x (replace_at slots i (Some y)) }}.
  Proof.
    iIntros (Hi Hslot Hflag) "[Hfn Hdec] Hflags Hb Hy".
    iDestruct "Hdec" as (dec) "Hdec".
    iApply (wp_tuple_replace _ _ _ _ _ _ _ _ _ _ Hi Hslot Hflag with "Hfn Hflags Hb Hy").
    iIntros "Hflags Hb _".
    iApply (wp_nullable_reference _ _ _ _ _ (val_to_of_loc NULL_loc) with "Hdec []");
      first iApply wp_if_precond_null.
    rewrite decide_True; last done. by iFrame.
  Qed.
End Fill.
