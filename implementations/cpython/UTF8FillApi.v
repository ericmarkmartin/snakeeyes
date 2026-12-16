From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringBuffers Memory.
From SnakeEyes.CAPI Require Import Unary Binary StringBuffers.
From SnakeEyes.CPython Require Import UnicodeData UnicodeUnit UCS4Header UTF8ViewFields
  UTF8ViewFrame UTF8ViewSource UTF8ViewApi UTF8ViewClients UTF8FillFrame UTF8FillResult
  UTF8FillEncode UTF8FillRows UTF8FillProfile UTF8Fill.
From SnakeEyes.Examples.StringBuffers Require Import Code Proof.

Local Open Scope Z_scope.

Section API.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable ve : view_env.
  Variable e : fill_env.
  Let tm := strings (codecs model).
  Local Notation source := (view_source model runtime receiver ve).

  Definition fill_input p x w s :=
    (∃ links path width, ⌜path ≠ CompactData true⌝ ∗
      fntbl_entry (ve_fill ve) (fill_body e) ∗ fill_accessors e links path ∗ fill_services token e ∗
      cache_record p path width (character_count s) NULL_loc 0 ∗
      (cache_record p path width (character_count s) NULL_loc 0 -∗
        writer_call model runtime receiver token e p path width x w s))%I.

  (* Only the uncached string case needs this implementation layer.
     A wrong receiver still calls PyErr_BadArgument and a cached value
     still returns the borrowed view without calling a writer. *)
  Definition fill_source p x w :=
    match payload tm w x, utf8_cache tm w x with
    | Some s, None => fill_input p x w s
    | _, _ => source p x w
    end.

  Definition fill_open p x w :=
    (view_receiver p (bool_decide (is_Some (payload tm w x))) ∗
      (view_receiver p (bool_decide (is_Some (payload tm w x))) -∗ fill_source p x w))%I.

  Definition fill_protocol :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗ fill_open p x w)%I.

  Lemma wp_fill_source p x w :
    fill_source p x w -∗ source p x w.
  Proof.
    rewrite /fill_source. destruct (payload tm w x) as [s|] eqn:Hs; last by iIntros "$".
    destruct (utf8_cache tm w x) as [data|] eqn:Hcache; first by iIntros "$".
    rewrite /view_source Hs Hcache.
    iIntros "(%links & %path & %width & %Hpath & Hfn & Haccess & Hservices & Hrow & Hencode)".
    iDestruct (cache_record_loan _ _ _ _ _ _ Hpath with "Hrow") as "[$ Hclose]".
    iIntros "Hmeta". iDestruct ("Hclose" with "Hmeta") as "[Hheader Hcache]".
    iApply (wp_unicode_fill_utf8 with "Hfn Haccess Hservices Hheader").
    iIntros "Hheader".
    by iApply (writer_profile _ _ _ _ _ _ _ _ _ _ _ Hpath with "(Hencode [$Hheader $Hcache])").
  Qed.

  Lemma fill_to_view :
    fill_protocol -∗ view_protocol model runtime receiver ve.
  Proof.
    iIntros "#H !>" (p x w) "Hp Hw". iDestruct ("H" with "Hp Hw") as "[$ Hsource]".
    iIntros "Htype". by iApply (wp_fill_source with "(Hsource Htype)").
  Qed.

  Theorem wp_filling_utf8 api :
    view_api_entries api ve -∗ fill_protocol -∗ utf8_api model runtime receiver api.
  Proof.
    iIntros "Hentries Hprotocol". iApply (wp_PyUnicode_AsUTF8AndSize with "Hentries").
    by iApply fill_to_view.
  Qed.

  Theorem wp_client_utf8_fill client api :
    fntbl_entry client (impl_client_utf8 api) -∗ view_api_entries api ve -∗
    fill_protocol -∗ utf8_api model runtime receiver client.
  Proof.
    iIntros "Hclient Hentries Hprotocol". iApply (wp_utf8 with "Hclient").
    by iApply (wp_filling_utf8 with "Hentries Hprotocol").
  Qed.

  Theorem wp_client_utf8_size_fill client api p x w :
    fntbl_entry client (impl_client_utf8_size api) -∗ view_api_entries api ve -∗
    fill_protocol -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ size_post model runtime receiver p x w }}.
  Proof.
    iIntros "Hclient Hentries Hprotocol Hp Hw".
    iApply (wp_utf8_size with "Hclient [Hentries Hprotocol] Hp Hw").
    by iApply (wp_filling_utf8 with "Hentries Hprotocol").
  Qed.
End API.
