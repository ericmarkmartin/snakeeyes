From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells Payload ContainerCode
  UnicodeCharCode UnicodeUnit UnicodeInline UnicodeData UnicodeReadHit CharKind UCS4Header
  UTF8FillFrame UTF8FillResult UTF8FillEncode UTF8ViewEnsure.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Fill.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition fill_accessors e links path :=
    (fntbl_entry (fe_kind e) impl_snakeeyes_unicode_kind ∗
     data_entries (fe_data e) links path ∗
     fntbl_entry (fe_length e) impl_PyUnicode_GET_LENGTH)%I.

  (* The public API does not take the scratch writer. It is allocated
     in this function's own frame and consumed on every return path. *)
  Theorem wp_unicode_fill_utf8 api e links h path width n P :
    fntbl_entry api (fill_body e) -∗ fill_accessors e links path -∗ fill_services token e -∗
    ucs_header h path width n -∗
    (ucs_header h path width n -∗ fill_encoder token e h (data_pointer h path) width n P) -∗
    WP call_ptr api h {{ view_status P }}.
  Proof.
    iIntros "Hfn (Hkind & Hdata & Hlength) Hservices Hheader Hnext".
    iApply (wp_fill_frame with "Hfn").
    iIntros (f) "Ha (Hn & Hk & Hd) Hscratch".
    data_jump.
    iApply (wps_unicode_inputs with "Hkind Hdata Hlength Hheader Ha Hk Hd Hn").
    iIntros "Hheader Ha Hk Hd Hn". iSpecialize ("Hnext" with "Hheader").
    iApply (wps_encode_dispatch with "Hservices [Ha Hd Hk Hn] Hscratch Hnext").
    rewrite /fill_inputs. by iFrame.
  Qed.
End Fill.
