From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Unary.
From SnakeEyes.CPython Require Import CharKind.

Local Open Scope Z_scope.

Definition character_width (n : Z) := if decide (n < 65536) then 2 else 4.
Definition character_type (n : Z) := if decide (n < 65536) then u16 else u32.

Definition character_data (api m : loc) it :=
  ((UnOp (CastOp PtrOp) PtrOp (LValue (Call (Val api)
     [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val m))%E])))
     at_offset{it_layout it, PtrOp, IntOp i32} (i2v 0 i32))%E.

Section Store.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  (* The caller lends one properly sized destination cell. It gets
     the cell back only after the implementation has stored the code
     point. The service need not predict the byte provenance. *)
  Definition unicode_destination api p it n R :=
    (WP call_ptr api p {{ d, ∃ dest, ⌜val_to_loc d = Some dest⌝ ∗
      dest ↦|it_layout it| ∗ (∀ v, ⌜val_to_Z v it = Some n⌝ -∗ dest ↦ v -∗ R) }})%I.

  Definition character_space api p n R :=
    (unicode_kind p (character_width n) ∗
      (unicode_kind p (character_width n) -∗ unicode_destination api p (character_type n) n R))%I.

  Lemma wps_character_store Q Ψ api m p it v n s R :
    has_layout_loc m void* -> val_to_Z v it = Some n ->
    m ↦ val_of_loc p -∗ unicode_destination api p it n R -∗
    (m ↦ val_of_loc p -∗ R -∗ WPs s {{ Q, Ψ }}) -∗
    WPs (character_data api m it <-{IntOp it} Val v; s) {{ Q, Ψ }}.
  Proof.
    iIntros (Hm Hv) "Hm Hdata Hnext". rewrite /character_data /LValue.
    wps_bind. iApply wp_right_operand. iApply wp_operand.
    iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hdata"). iIntros (d) "Hdest".
    iDestruct "Hdest" as (dest Hd) "[Hmem Hclose]".
    iAssert (loc_in_bounds dest 0) as "#Hb".
    { iDestruct "Hmem" as (old) "(_ & _ & Hmem)".
      by iApply (heap_mapsto_loc_in_bounds_0 with "Hmem"). }
    iApply (wp_cast_loc _ _ dest); first done. iNext.
    iApply (wp_ptr_offset _ _ dest _ _ 0); [done|done|by rewrite offset_loc_0|].
    iNext. rewrite offset_loc_0.
    iApply (wps_store _ _ _ (IntOp it) with "Hmem"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (_) "Hmem". iApply ("Hnext" with "Hm"). by iApply ("Hclose" with "[] Hmem").
  Qed.
End Store.
