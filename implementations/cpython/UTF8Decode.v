From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Representation StatefulDecode.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import CString Reference ObjectCall StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeDecode UnicodeWorker
  UTF8Frame UTF8Count UTF8Build UTF8ASCII.

Local Open Scope Z_scope.

Lemma built_count_written {O E} req (saved : option val) (out : api_result O E) :
  counted req = match saved with None => false | Some _ => true end ->
  built_count saved (input req) out = ascii_written req out.
Proof.
  intros H. destruct out; last done. rewrite /ascii_written /consumed H.
  destruct saved; last done. by rewrite /character_count /= Z.sub_0_r.
Qed.

Section Decode.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable decoded : decoder_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation model := (strings decoded).
  Local Notation support := (ascii_support model runtime owned).
  Local Notation inputs := (supplied (Stateful U8)).

  Definition utf8_decoded a saved req w out :=
    (∃ written after, ⌜StatefulDecode.decode decoded U8 req w out written after⌝ ∗
      restored a saved req (order_after U8 req) written ∗ runtime after (pending_error out))%I.

  Definition utf8_ready e rt a req w :=
    support e rt (source_ptr a) (count a) (input req) w.

  (* The caller's order and errors slots are framed through the entire
     worker. In particular this call never looks up the named handler. *)
  Theorem run_utf8_ascii e core rt a saved req w :
    ascii_decode_effect decoded -> Forall ascii_range (input req) ->
    fntbl_entry core (utf8_body e) -∗ utf8_ready e rt a req w -∗
    inputs a saved req -∗ runtime w None -∗
    run (object_binding owned (utf8_worker_call core)) a (utf8_decoded a saved req w).
  Proof.
    iIntros (Heffect Hbytes) "Hfn Huse (%Hlayout & Hp & Herrors & Horder & Hcount) Hw".
    destruct Hlayout as (_ & Hi & Hcount & Horder).
    iPoseProof (wp_utf8_build _ _ _ e core rt _ _ (errors_ptr a) _ _ _ _ Hi Hbytes
      with "Hfn Huse Hp Hcount Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[Hp H]".
    iDestruct "H" as (out after Hbuild) "[Hcount Href]".
    have Hdecode := ascii_decode_call decoded req w out after Heffect Horder Hbytes Hbuild.
    iEval (rewrite (built_count_written req saved out Hcount)) in "Hcount".
    iAssert (restored a saved req (order_after U8 req) (ascii_written req out))
      with "[Hp Herrors Horder Hcount]" as "Hrest".
    { rewrite /restored /order_after Horder. by iFrame. }
    iExists out. destruct out; iDestruct "Href" as "[Href Hw]"; iFrame "Href";
      iExists _, after; iFrame "Hw Hrest"; done.
  Qed.

  Theorem run_stateful_ascii e api core rt a saved req w :
    ascii_decode_effect decoded -> Forall ascii_range (input req) ->
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ utf8_ready e rt a req w -∗
    inputs a saved req -∗ runtime w None -∗
    run (object_binding owned (call_decoder (Stateful U8) api)) a (utf8_decoded a saved req w).
  Proof.
    iIntros (Heffect Hbytes) "Hapi Hfn Huse Ha Hw".
    iDestruct "Ha" as "[%Hlayout Ha]". have Hi := proj1 (proj2 Hlayout).
    iApply (wp_PyUnicode_DecodeUTF8Stateful _ _ _ _ _ _ _ _ Hi with "Hapi").
    iApply (run_utf8_ascii e core rt _ _ _ _ Heffect Hbytes with "Hfn Huse [Ha] Hw").
    by iFrame.
  Qed.

  Definition ascii_services e rt :=
    (□ ∀ a saved req w, ⌜layout_ok (Stateful U8) a saved req ∧
      Forall ascii_range (input req)⌝ -∗ utf8_ready e rt a req w)%I.

  Definition utf8_nonascii core :=
    (□ ∀ a saved req w, ⌜¬ Forall ascii_range (input req)⌝ -∗
      inputs a saved req -∗ runtime w None -∗
      run (object_binding owned (utf8_worker_call core)) a (utf8_decoded a saved req w))%I.

  (* A fully general contract still requires the non-ASCII writer paths
     and helper support for every input satisfying the API layout. *)
  Theorem wp_utf8_worker_split e core rt :
    ascii_decode_effect decoded ->
    fntbl_entry core (utf8_body e) -∗ ascii_services e rt -∗ utf8_nonascii core -∗
    utf8_worker decoded runtime owned core.
  Proof.
    iIntros (Heffect) "#Hfn #Huse #Hother !>". iIntros (a saved req w) "Ha Hw".
    destruct (ascii_test (input req)) as [Hbytes|Hother].
    - iDestruct "Ha" as "[%Hlayout Ha]".
      iPoseProof ("Huse" $! a saved req w with "[]") as "Hready"; first done.
      iApply (run_utf8_ascii _ _ _ _ _ _ _ Heffect Hbytes with "Hfn Hready [Ha] Hw").
      by iFrame.
    - by iApply ("Hother" with "[] Ha Hw").
  Qed.
End Decode.
