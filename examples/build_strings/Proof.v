From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs WideText BuildStrings.
From SnakeEyes.CAPI Require Import Forward Reference CString Ssize Vararg BuildInput BuildStrings.
Require SnakeEyes.CAPI.VaList.
From SnakeEyes.Examples.BuildStrings Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable cm : codec_model W O E.
  Variable wm : wide_model W O E.
  Variable none : O.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation action := (convert cm wm none).
  Local Notation api := (string_api cm wm none runtime owned).
  Local Notation fmt := (BuildInput.format spelling).

  Lemma wp_string client build :
    fntbl_entry client (impl_client_string build) -∗
    api (signature ByteString false) build -∗ api (signature ByteString false) client.
  Proof.
    refine (wp_forward_input spelling args storage action runtime owned
      (signature ByteString false) "fmt" ["source"] client build _ _); [done|check_forwarder].
  Qed.

  Lemma wp_counted client build :
    fntbl_entry client (impl_client_counted build) -∗
    api (signature ByteString true) build -∗ api (signature ByteString true) client.
  Proof.
    refine (wp_forward_input spelling args storage action runtime owned
      (signature ByteString true) "fmt" ["source";"n"] client build _ _); [done|check_forwarder].
  Qed.

  Lemma wp_wide client build :
    fntbl_entry client (impl_client_wide build) -∗
    api (signature WideString false) build -∗ api (signature WideString false) client.
  Proof.
    refine (wp_forward_input spelling args storage action runtime owned
      (signature WideString false) "fmt" ["source"] client build _ _); [done|check_forwarder].
  Qed.

  Lemma wp_counted_wide client build :
    fntbl_entry client (impl_client_counted_wide build) -∗
    api (signature WideString true) build -∗ api (signature WideString true) client.
  Proof.
    refine (wp_forward_input spelling args storage action runtime owned
      (signature WideString true) "fmt" ["source";"n"] client build _ _); [done|check_forwarder].
  Qed.

  Theorem wp_counted_utf8 client build f p v s w :
    valid_text s -> existsb surrogate s = false ->
    index_value v (character_count (flat_map utf8_char s)) ->
    fntbl_entry client (impl_client_counted build) -∗
    api (signature ByteString true) build -∗ cstring_fraction f.1 f.2 [115;35] -∗
    byte_buffer p (flat_map utf8_char s) -∗ runtime w None -∗
    WP Call (Val client) [Val f.1;Val p;Val v] {{ r,
      cstring_fraction f.1 f.2 [115;35] ∗ byte_buffer p (flat_map utf8_char s) ∗
      ∃ out after, new_ref_result runtime owned out after r ∗
        ⌜match out with
         | Returned x => string_view (Codecs.strings cm) after x s
         | Raised _ => True
         end⌝ }}.
  Proof.
    iIntros (Hvalid Hplain Hn) "Hfn Hapi Hf Hp Hw".
    iPoseProof (wp_counted with "Hfn Hapi") as "H".
    set bytes := flat_map utf8_char s. set n := character_count bytes.
    have Hscan : scan (Some n) = false.
    { apply Z.ltb_ge. unfold n,character_count. lia. }
    iPoseProof (wp_sized cm wm none runtime owned client f p UTF8String v n (Some bytes) w
      Hn with "H Hf [Hp] Hw") as "H".
    { iSplit; first by iPureIntro; apply explicit; [unfold n,character_count; lia|done].
      cbn [data format_kind count]. by rewrite Hscan. }
    iApply (wp_wand with "H"). iIntros (r) "($ & [_ Hp] & H)".
    iEval (cbn [data format_kind count]; rewrite Hscan) in "Hp". iFrame "Hp".
    iDestruct "H" as ([x|e] after Hconvert) "H".
    - iExists (Returned x),after. iFrame. iPureIntro.
      exact (utf8_exact cm wm none UTF8String (Some n) s w x after I Hvalid Hplain Hconvert).
    - iExists (Raised e),after. by iFrame.
  Qed.
End Clients.
