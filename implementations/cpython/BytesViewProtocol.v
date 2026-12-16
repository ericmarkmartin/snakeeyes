From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Codecs StringBuffers.
From SnakeEyes.CAPI Require Import Unary StringBuffers.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck Payload UnicodeSized
  BytePrefix BytesViewFrame BytesViewGuard BytesViewRequired.

Local Open Scope Z_scope.

Inductive bytes_request := AddressOnly | WithLength | CheckNUL.

Definition bytes_request_of (saved : option val) :=
  if available saved then WithLength else CheckNUL.

Section Protocol.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition bytes_failure reason p x w :=
    (∃ err after, ⌜fail model reason w err after⌝ ∗ receiver p x ∗ runtime after (Some err))%I.

  Definition bytes_output_error e :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      WP bytes_bad_output e {{ _, bytes_failure MissingOutput p x w }})%I.

  Definition bytes_size_field request p n :=
    match request with AddressOnly => emp%I | _ => var_size p n end.

  (* The store precedes the embedded-NUL exception. In that case the
     exception service must leave the same bytes available for a loan. *)
  Definition bytes_restored e p x w (row : iProp Σ) :=
    (WP text_set (bv_set e) (bv_value_exc e) (bv_nul e) {{ _,
      ∃ err after, ⌜fail model EmbeddedNUL w err after⌝ ∗ receiver p x ∗
        row ∗ (row -∗ runtime after (Some err)) }})%I.

  Definition bytes_finish e p x w request bs (row : iProp Σ) :=
    match request with
    | CheckNUL => if bytes_nul bs then row -∗ bytes_restored e p x w row
                  else receiver p x ∗ (row -∗ runtime w None)
    | _ => receiver p x ∗ (row -∗ runtime w None)
    end%I.

  Definition bytes_open e p x w request :=
    (∃ t flags, object_type p t ∗ type_flags t flags ∗
      if bytes_flag flags then
        ∃ bs q, ⌜buffer (codecs model) Bytes w x = Some (byte_val <$> bs) ∧
          location model BytesView w x = Some (p +ₗ 32) ∧ (q ≤ 1)%Qp⌝ ∗
          loc_in_bounds p 40 ∗ bytes_size_field request p (Z.of_nat (length bs)) ∗
          (p +ₗ 32) ↦{q} terminated bs ∗ (object_type p t -∗ type_flags t flags -∗
            bytes_size_field request p (Z.of_nat (length bs)) -∗
            bytes_finish e p x w request bs ((p +ₗ 32) ↦{q} terminated bs))
      else ⌜buffer (codecs model) Bytes w x = None⌝ ∗
        (type_flags t flags -∗ bytes_named_error e t (object_type p t)
          (bytes_failure ExpectedBytes p x w)))%I.

  Definition bytes_protocol e request :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗ bytes_open e p x w request)%I.

  Lemma bytes_named_wand e t (P Q R : iProp Σ) :
    bytes_named_error e t P Q -∗ (Q -∗ R) -∗ bytes_named_error e t P R.
  Proof.
    iIntros "(%exc & %name & %q & %Hlay & Hcell & Hname & Hfail) Hk".
    iExists exc, name, q. iFrame. iSplit; first done.
    iIntros "HP Hcell Hname". iApply (wp_wand with "(Hfail HP Hcell Hname)").
    iIntros (_) "HQ". by iApply "Hk".
  Qed.
End Protocol.
