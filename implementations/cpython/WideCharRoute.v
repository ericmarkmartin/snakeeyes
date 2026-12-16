From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UnicodeReadHit UnicodeState CharKind
  UnicodeData UCS4Branch UCS4Widen WideCharFrame WideCharHeader.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition wc_source (e : wide_env) a :=
  Call (Val (wc_data e)) [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E].

Definition wc_begin (byte : bool) := if byte then "#2" else "#9".

Definition wc_arm width :=
  match width with ByteWidth => wc_begin true | ShortWidth => wc_begin false | LongWidth => "#16" end.

Section Route.
  Context `{!refinedcG Σ}.

  (* The 4-byte arm takes the first branch. The narrower arms reread
     the state byte before choosing their respective copy loops. *)
  Lemma wps_wc_arm e f h path width Φ :
    loc_in_bounds h 40 -∗ pointer_word (wf_text f) h -∗ char_location h path width -∗
    (pointer_word (wf_text f) h -∗ char_location h path width -∗
      WPs Goto (wc_arm width) {{ wide_blocks e f, wide_post f Φ }}) -∗
    WPs Goto "#0" {{ wide_blocks e f, wide_post f Φ }}.
  Proof.
    iIntros "#Hb Ha (%n & %Hkind & Hstate & Hfields) Hnext".
    wide_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_wchar_mask with "Hb Ha Hstate"). iIntros (x Hx) "Ha Hstate".
    rewrite Hkind in Hx. iApply (wp_int_eq _ _ _ (4 * unit_kind width) 16); [done|done|]. iNext.
    destruct width.
    3: { iApply (wps_if _ _ _ _ _ _ _ 1); first done.
         iApply ("Hnext" with "Ha [Hstate Hfields]"). iExists n. by iFrame. }
    all: iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    all: wide_jump; wide_jump; wps_bind; iApply wp_left_operand.
    all: iApply (wp_wchar_mask with "Hb Ha Hstate"); iIntros (y Hy) "Ha Hstate".
    all: iApply (wp_int_eq _ _ _ (4 * kind_bits n) 4); [done|done|]; iNext; rewrite Hkind.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply ("Hnext" with "Ha [Hstate Hfields]"). iExists n. by iFrame.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply ("Hnext" with "Ha [Hstate Hfields]"). iExists n. by iFrame.
  Qed.

  Lemma wp_wc_source e links f h path width (Φ : val -> iProp Σ) :
    data_entries (wc_data e) links path -∗ pointer_word (wf_text f) h -∗
    char_location h path width -∗
    (pointer_word (wf_text f) h -∗ char_location h path width -∗ Φ (val_of_loc (data_pointer h path))) -∗
    WP wc_source e (wf_text f) {{ Φ }}.
  Proof.
    iIntros "Hdata Ha (%n & %Hkind & Hstate & Hfields) Hnext".
    rewrite /wc_source. iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
    iApply (read_cursor with "Ha"). iIntros "Ha". iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iPoseProof (wp_PyUnicode_DATA with "Hdata Hstate Hfields") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (d) "(%Heq & Hstate & Hfields)". subst d.
    iApply ("Hnext" with "Ha [Hstate Hfields]"). iExists n. by iFrame.
  Qed.
End Route.
