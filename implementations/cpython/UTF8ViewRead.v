From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields Payload SequenceCheck IntegerCell
  UnicodeState UnicodeInline UTF8ViewCode UTF8ViewFlags UTF8ViewFields.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record view_links := ViewLinks {
  view_guard : view_flags;
  view_raw : loc;
  view_pointer : loc;
  view_length : loc
}.

Section Read.
  Context `{!refinedcG Σ}.

  Definition view_entries e :=
    (view_flag_entries (view_guard e) ∗
     fntbl_entry (view_raw e) impl__PyUnicode_UTF8 ∗
     fntbl_entry (view_pointer e) (impl_PyUnicode_UTF8 (view_test (view_guard e)) (view_raw e)) ∗
     fntbl_entry (view_length e) (impl_PyUnicode_UTF8_LENGTH (view_test (view_guard e))))%I.

  (* The two metadata locations overlap the compact ASCII payload.
     The flag chooses exactly one collection of fields to lend. *)
  Definition view_route p (inline : bool) k size :=
    (if inline then
      (⌜k = inline_data p true⌝ ∗ loc_in_bounds k 0 ∗ unicode_length p size)%I
     else view_cache p k size).

  Definition view_meta p k size :=
    (∃ n, state_byte p n ∗ view_route p (utf8_inline n) k size)%I.

  Lemma wps_view_route e a p n yes no join blocks Φ :
    has_layout_loc a void* ->
    view_flag_entries e -∗ a ↦ val_of_loc p -∗ state_byte p n -∗
    (a ↦ val_of_loc p -∗ state_byte p n -∗
      WPs (if utf8_inline n then yes else no) {{ blocks, Φ }}) -∗
    WPs (if{IntOp i32, join}: Call (Val (view_test e)) [UnOp (CastOp PtrOp) PtrOp
      (use{PtrOp} (Val a))%E] then yes else no) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha) "Hflags Ha Hstate Hnext". wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iPoseProof (wp_PyUnicode_IS_COMPACT_ASCII with "Hflags Hstate") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[-> Hstate]".
    destruct (utf8_inline n).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Ha Hstate").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply ("Hnext" with "Ha Hstate").
  Qed.

  Theorem wp_PyUnicode_UTF8 e p k size :
    view_entries e -∗ view_meta p k size -∗
    WP call_ptr (view_pointer e) p {{ r, ⌜r = val_of_loc k⌝ ∗ view_meta p k size }}.
  Proof.
    iIntros "(Hflags & Hraw & Hfn & _) (%n & Hstate & Hroute)".
    iApply (wp_pointer_blocks "op" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". data_jump.
    iApply (wps_view_route _ _ _ _ _ _ _ _ _ Ha with "Hflags Ha Hstate"). iIntros "Ha Hstate".
    destruct (utf8_inline n) eqn:Hinline.
    - iDestruct "Hroute" as "(-> & #Hb & Hlen)". data_jump. wps_bind.
      iApply (wp_inline_data _ _ true _ Ha with "Ha Hb").
      iIntros "Ha". iApply wps_return. iFrame "Ha". iSplit; first done.
      iExists n. rewrite Hinline /view_route. by iFrame "∗ Hb".
    - iDestruct "Hroute" as "(#Hb & Hlen & Hptr)". data_jump. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof (wp__PyUnicode_UTF8 with "Hraw Hb Hptr") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr Hptr]".
      iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iFrame "Ha". iSplit; first done. iExists n. rewrite Hinline /view_route /view_cache.
      by iFrame "∗ Hb".
  Qed.

  Local Lemma wp_member_value e P k (Φ : val -> iProp Σ) :
    reads_ptr P e k -∗ P -∗
    (P -∗ WP (use{IntOp i64} (Val k))%E {{ Φ }}) -∗
    WP (use{IntOp i64} e)%E {{ Φ }}.
  Proof.
    iIntros "#Hread HP Hnext". wp_bind. by iApply ("Hread" with "HP Hnext").
  Qed.

  Theorem wp_PyUnicode_UTF8_LENGTH e p k size :
    view_entries e -∗ view_meta p k size -∗
    WP call_ptr (view_length e) p {{ r, ⌜val_to_Z r i64 = Some size⌝ ∗ view_meta p k size }}.
  Proof.
    iIntros "(Hflags & _ & _ & Hfn) (%n & Hstate & Hroute)".
    iApply (wp_pointer_blocks "op" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". data_jump.
    iApply (wps_view_route _ _ _ _ _ _ _ _ _ Ha with "Hflags Ha Hstate"). iIntros "Ha Hstate".
    destruct (utf8_inline n) eqn:Hinline.
    - iDestruct "Hroute" as "(-> & #Hb & Hlen)". data_jump. wps_bind.
      iPoseProof (read_local a p Ha) as "#Hlocal".
      iPoseProof (read_cast with "Hlocal") as "#Hread".
      iApply (read_int_field _ _ _ struct_unicode_ascii "length" i64 size _ ltac:(by eexists)
        with "Hread Ha Hlen"). iIntros (r Hr) "Ha Hlen". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iFrame "Ha". iSplit; first done. iExists n. rewrite Hinline /view_route. by iFrame "∗ Hb".
    - iDestruct "Hroute" as "(#Hb & Hlen & Hptr)". data_jump. wps_bind.
      iPoseProof (read_view_member _ _ "utf8_length" Ha ltac:(by eexists) with "Hb") as "#Hread".
      iApply (wp_member_value with "Hread Ha"). iIntros "Ha".
      iApply (wp_read_integer with "Hlen"). iIntros (r Hr) "Hlen". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iFrame "Ha". iSplit; first done. iExists n. rewrite Hinline /view_route /view_cache.
      by iFrame "∗ Hb".
  Qed.
End Read.
