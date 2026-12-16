From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StatefulDecode UTF8Parse.
Require SnakeEyes.Iris.StatefulDecode.
From SnakeEyes.CAPI Require Import CString Reference ObjectCall StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeDecode UnicodeInput.

Local Open Scope Z_scope.

Definition utf8_worker_call (core : loc) (a : buffers) :=
  utf8_core core (source_ptr a) (count a) (errors_ptr a) (consumed_ptr a).

Section Worker.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable decoded : decoder_model W O E.
  Variable ordinary : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  (* _Py_ERROR_UNKNOWN is the explicit third parameter of the inner
     decoder. The four public arguments keep the stateful interface. *)
  Definition utf8_worker core :=
    Iris.StatefulDecode.decode_spec decoded runtime (supplied (Stateful U8)) restored U8
      (object_binding owned (utf8_worker_call core)).

  Theorem wp_stateful_utf8 api core :
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    utf8_worker core -∗ decoder_spec decoded runtime owned (Stateful U8) api.
  Proof.
    iIntros "#Hfn #Hcore !>" (a saved req w) "Ha Hw".
    iDestruct "Ha" as "[%Hlayout Ha]". have Hi := proj1 (proj2 Hlayout).
    iPoseProof ("Hcore" $! a saved req w with "[Ha] Hw") as "Hrun"; first by iFrame.
    by iApply (wp_PyUnicode_DecodeUTF8Stateful _ _ _ _ _ _ _ _ Hi with "Hfn Hrun").
  Qed.

  (* A caller omitting the consumed slot needs only the final-input
     contract. No assumptions about incremental writes are needed. *)
  Definition final_decoder api :=
    (□ ∀ p iv q data errors w,
      ⌜val_to_Z iv ssize_t = Some (character_count data)⌝ -∗
      byte_buffer p data -∗ optional_cstring q errors -∗ runtime w None -∗
      WP stateful_call api p iv q NULL_loc {{ v, byte_buffer p data ∗
        optional_cstring q errors ∗ object_post runtime owned
          (decode_call ordinary UTF8 errors data w) v }})%I.

  Lemma stateful_final api :
    shared_utf8 decoded ordinary ->
    decoder_spec decoded runtime owned (Stateful U8) api -∗ final_decoder api.
  Proof.
    iIntros (Hshared) "#Hapi !>". iIntros (p iv q data errors w Hi) "Hdata Herrors Hw".
    iDestruct (input_nonnegative with "Hdata") as %Hbytes.
    iAssert (⌜p.2 ≠ 0⌝)%I as %Hnz.
    { iDestruct "Hdata" as (bs [Hnz _]) "_". done. }
    set a := Buffers p iv q NULL_loc NULL_loc.
    iPoseProof ("Hapi" $! a None (final_utf8 data errors) w with "[Hdata Herrors] Hw") as "Hrun".
    { rewrite /supplied /a /=. by iFrame. }
    iApply (wp_wand with "Hrun"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]".
    iDestruct "H" as (written after Hstep) "(Hrest & Hw)".
    apply (final_utf8_call _ _ _ _ _ _ _ _ Hshared Hbytes) in Hstep as [-> Hdecode].
    iDestruct "Hrest" as "($ & $ & _)". iExists out, after. iSplit; first done.
    destruct out; by iFrame.
  Qed.

  Theorem wp_final_utf8 api core :
    shared_utf8 decoded ordinary ->
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    utf8_worker core -∗ final_decoder api.
  Proof.
    iIntros (Hshared) "Hfn Hcore". iApply (stateful_final _ Hshared).
    by iApply (wp_stateful_utf8 with "Hfn Hcore").
  Qed.
End Worker.
