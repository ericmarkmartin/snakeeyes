From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed Stack.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell Payload PayloadCall
  UCS4Start UCS4Widen UnicodeJoinProbe UnicodeSliceFrame UnicodeSliceOffset.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ul_kind_call (api : loc) (kv : val) (data : loc) (nv : val) :=
  Call (Val api) [Val kv; Val data; Val nv].

Section Input.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Definition ul_ascii_span e d i n Φ :=
    (loc_in_bounds (d +ₗ i) 0 ∗
      ∀ v, ⌜val_to_Z v i64 = Some n⌝ -∗
        WP call_index (ul_from_ascii e) (d +ₗ i) v {{ Φ }})%I.

  Definition ul_kind_span e d width i n Φ :=
    (⌜(width * i)%Z ∈ i64⌝ ∗ loc_in_bounds (d +ₗ (width * i)%Z) 0 ∗
      ∀ k v, ⌜val_to_Z k i32 = Some width⌝ -∗ ⌜val_to_Z v i64 = Some n⌝ -∗
        WP ul_kind_call (ul_from_kind e) k (d +ₗ (width * i)%Z) v {{ Φ }})%I.

  Definition ul_input e p i n Φ :=
    (∃ P (ascii : bool) width d,
      uj_value P (call_ptr (ul_ascii e) p) u32 (bool_to_Z ascii) ∗
      (if ascii then emp else uj_value P (call_ptr (ul_kind e) p) i32 width) ∗
      reads_ptr P (call_ptr (ul_data e) p) d ∗ P ∗
      (P -∗ if ascii then ul_ascii_span e d i n Φ else ul_kind_span e d width i n Φ))%I.

  Lemma wps_ul_data e f p d P s blocks Φ :
    reads_ptr P (call_ptr (ul_data e) p) d -∗
    pointer_word (ul_self f) p -∗ P -∗ ul_buffer f ↦|void*| -∗
    (pointer_word (ul_self f) p -∗ P -∗ pointer_word (ul_buffer f) d -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (Val (ul_buffer f) <-{PtrOp}
      UnOp (CastOp PtrOp) PtrOp (size_call_expr (ul_data e) (ul_self f)); s) {{ blocks, Φ }}.
  Proof.
    iIntros "Hget Ha HP Hd Hnext". wps_bind.
    iPoseProof (read_payload_word (ul_self f) with "Hget") as "#Hcall".
    iPoseProof (read_cast with "Hcall") as "#Hdata".
    iApply ("Hdata" with "[$Ha $HP]"). iIntros "[Ha HP]".
    iApply (wps_set_word with "Hd"). by iApply ("Hnext" with "Ha HP").
  Qed.

  Lemma wps_ul_ascii e f p d P i j n Φ :
    reads_ptr P (call_ptr (ul_data e) p) d -∗ pointer_word (ul_self f) p -∗
    ul_fields f i j n -∗ ul_locals f -∗ P -∗ (P -∗ ul_ascii_span e d i n Φ) -∗
    WPs Goto "#4" {{ ul_blocks e f, ul_post f Φ }}.
  Proof.
    iIntros "Hdata Ha (Hi & Hj & Hn) [Hk Hd] HP Hnext".
    ul_jump. iApply (wps_ul_data e f with "Hdata Ha HP Hd"). iIntros "Ha HP Hd".
    iDestruct ("Hnext" with "HP") as "[#Hb Hcall]".
    iPoseProof (read_ul_byte (ul_buffer f) (ul_low f) with "Hb") as "#Haddr".
    iPoseProof (read_cast with "Haddr") as "#Hread".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hread" with "[$Hd $Hi]"). iIntros "[Hd Hi]".
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply (wp_wand with "(Hcall [])"); first done. iIntros (r) "Hout".
    iDestruct (forget_word with "Hd") as "Hd". iApply wps_return.
    by iApply (ul_finish _ _ i j n with "Ha [$Hi $Hj $Hn] [$Hk $Hd] Hout").
  Qed.

  Lemma wps_ul_kind e f p d P width i j n Φ :
    uj_value P (call_ptr (ul_kind e) p) i32 width -∗
    reads_ptr P (call_ptr (ul_data e) p) d -∗ pointer_word (ul_self f) p -∗
    ul_fields f i j n -∗ ul_locals f -∗ P -∗ (P -∗ ul_kind_span e d width i n Φ) -∗
    WPs Goto "#5" {{ ul_blocks e f, ul_post f Φ }}.
  Proof.
    iIntros "#Hwidth Hdata Ha (Hi & Hj & Hn) [Hk Hd] HP Hnext".
    ul_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply ("Hwidth" with "HP"). iIntros (k Hk) "HP".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hk with "Hk"). iIntros "Hk".
    iApply (wps_ul_data e f with "Hdata Ha HP Hd"). iIntros "Ha HP Hd".
    iDestruct ("Hnext" with "HP") as "(%Hfit & #Hb & Hcall)".
    iPoseProof (read_ul_scaled (ul_buffer f) (ul_width f) (ul_low f) d width i Hfit with "Hb") as "#Haddr".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_read_integer with "Hk"). iIntros (kv Hkv) "Hk".
    iApply ("Haddr" with "[$Hd $Hk $Hi]"). iIntros "(Hd & Hk & Hi)".
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply (wp_wand with "(Hcall [] [])"); [done|done|]. iIntros (r) "Hout".
    iDestruct (forget_word with "Hd") as "Hd". iDestruct (forget_integer with "Hk") as "Hk".
    iApply wps_return. by iApply (ul_finish _ _ i j n with "Ha [$Hi $Hj $Hn] [$Hk $Hd] Hout").
  Qed.
End Input.
