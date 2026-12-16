From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Stack Unary Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen ReferenceTemps
  SequenceCheck BytesViewGuard BytesReallocFrame BytesReallocGuard.
Require SnakeEyes.CPython.ProtocolCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition br_report e := Call (Val (br_bad e)) [Val (br_file e); Val (i2v 3176 i32)].

Section Check.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  Definition br_check e api p t P :=
    (fntbl_entry api (br_body e) ∗
     fntbl_entry (br_feature e) ProtocolCode.impl_PyType_HasFeature ∗
     reads_ptr P (call_ptr (br_type e) p) t)%I.

  Lemma wp_br_checked e api pv iv n p t flags P Φ :
    val_to_Z iv i64 = Some n ->
    br_check e api p t P -∗ pointer_word pv p -∗ P -∗ type_flags t flags -∗
    (∀ s, br_control s pv n p -∗ pointer_word pv p -∗ P -∗ type_flags t flags -∗
      WPs Goto (if br_reject flags n then "#27" else "#28") {{ br_blocks e s, br_post s Φ }}) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hi) "(Hfn & Hfeature & Hget) Hp HP Hflags Hnext".
    iApply (wp_br_frame _ _ _ _ _ _ Hi with "Hfn"). iIntros (s) "Ha Hb Hv Ho Ht".
    by iApply (wps_br_guard with "Hfeature Hget [$Ha $Hb $Hv $Ho $Ht] Hp HP Hflags Hnext").
  Qed.

  (* The destructor gets access to the cleared slot. It may reenter and
     change it before the internal error is reported. *)
  Lemma wp_br_bad e api pv iv n p t flags P Φ :
    val_to_Z iv i64 = Some n -> br_reject flags n = true ->
    br_check e api p t P -∗ pointer_word pv p -∗ P -∗ type_flags t flags -∗
    (pointer_word pv NULL_loc -∗ P -∗ type_flags t flags -∗
      WP call_ptr (br_dec e) p {{ _, WP br_report e {{ _, Φ (i2v (-1) i32) }} }}) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hi Hbad) "Hcheck Hp HP Hflags Hdrop".
    iApply (wp_br_checked _ _ _ _ _ _ _ _ _ _ Hi with "Hcheck Hp HP Hflags").
    iIntros (s) "([Ha Hb] & [%Hv Hv] & Ho & Ht) Hp HP Hflags".
    rewrite Hbad. br_jump. iPoseProof (forget_word with "Hp") as "Hp".
    iApply (wps_word with "[] Ha Hp"); first iApply read_cursor. iIntros "Ha Hp".
    iPoseProof ("Hdrop" with "Hp HP Hflags") as "Hdrop".
    iApply (wps_release_local _ _ _ _ _ _ _ Hv with "Hv Hdrop"). iIntros "Hv Herror".
    wps_bind. iApply (wp_wand with "Herror"). iIntros (v) "Hout". iApply wps_exprs.
    iApply step_fupd_intro; [done|iNext].
    wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply wps_return. iPoseProof (forget_word with "Ha") as "Ha".
    iPoseProof (forget_integer with "Hb") as "Hb". rewrite /br_post. by iFrame.
  Qed.
End Check.
