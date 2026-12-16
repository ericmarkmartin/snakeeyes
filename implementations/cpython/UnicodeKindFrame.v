From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Indexed.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UCS4Widen UnicodeSized
  UnicodeSliceCode UnicodeSliceInput.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record uk_symbols := UKSymbols {
  uk_system : loc; uk_value : loc; uk_bad : loc; uk_negative : loc; uk_set : loc;
  uk_one : loc; uk_two : loc; uk_four : loc
}.

Definition uk_body u :=
  impl_PyUnicode_FromKindAndData (uk_system u) (uk_value u) (uk_bad u) (uk_negative u)
    (uk_set u) (uk_one u) (uk_two u) (uk_four u).

Definition uk_blocks u (a b c : loc) :=
  subst_stmt [("kind", val_of_loc a); ("buffer", val_of_loc b); ("size", val_of_loc c)]
    <$> f_code (uk_body u).

Ltac uk_jump :=
  iApply wps_goto; [by rewrite /uk_blocks lookup_fmap|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uk_post a b c Φ v :=
    (a ↦|it_layout i32| ∗ b ↦|void*| ∗ c ↦|it_layout i64| ∗ Φ v)%I.

  Definition uk_call api d n Φ :=
    (∀ v, ⌜val_to_Z v i64 = Some n⌝ -∗ WP call_index api d v {{ Φ }})%I.

  Lemma wp_uk_frame api u kv d nv k n Φ :
    val_to_Z kv i32 = Some k -> val_to_Z nv i64 = Some n ->
    fntbl_entry api (uk_body u) -∗
    (∀ a b c, integer_field a i32 k -∗ pointer_word b d -∗ integer_field c i64 n -∗
      WPs Goto "#0" {{ uk_blocks u a b c, uk_post a b c Φ }}) -∗
    WP ul_kind_call api kv d nv {{ Φ }}.
  Proof.
    iIntros (Hk Hn) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [kv; val_of_loc d; nv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first exact (val_to_Z_length _ _ _ Hk).
      constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hn)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? more ? Hc Hmore]; subst. inversion Hmore; subst.
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iExists (uk_post a b c Φ). iSplitL.
      + iApply ("Hbody" $! a b c with "[Ha] [$Hb] [Hc]").
        * iSplit; first done. iExists kv. by iFrame.
        * done.
        * iSplit; first done. iExists nv. by iFrame.
      + iIntros (v) "(Ha & Hb & Hc & Hout)". simpl. by iFrame.
  Qed.

  Lemma wps_uk_call api a b c d n Q Φ :
    a ↦|it_layout i32| -∗ pointer_word b d -∗ integer_field c i64 n -∗ uk_call api d n Φ -∗
    WPs Return (Call (Val api) [use{PtrOp} (Val b); use{IntOp i64} (Val c)])%E
      {{ Q, uk_post a b c Φ }}.
  Proof.
    iIntros "Ha Hb Hc Hcall". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply (wp_read_integer with "Hc"). iIntros (v Hv) "Hc".
    iApply (wp_wand with "(Hcall [])"); first done. iIntros (r) "Hout".
    iDestruct (forget_word with "Hb") as "Hb". iDestruct (forget_integer with "Hc") as "Hc".
    iApply wps_return. by iFrame.
  Qed.
End Frame.
