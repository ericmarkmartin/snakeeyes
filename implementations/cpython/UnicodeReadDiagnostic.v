From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Text Errors FormattedErrors Metadata.
From SnakeEyes.CAPI Require Import Indexed Reference Errors Text.
From SnakeEyes.CPython Require Import DiagnosticServices DiagnosticLiteral
  UnicodeDiagnostic UnicodeReadFrame UnicodeReadBounds UnicodeReadApi UnicodeReadClients.
From SnakeEyes.Examples.Text Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition char_index_message := ascii "string index out of range".

Section Diagnostic.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable cls : O.
  Variable h : loc.
  Local Notation errors := (exceptions_api em).
  Local Notation access := (literal_access errors runtime inner receiver cls).
  Local Notation entries := (site_entries em inner receiver owned).

  (* One miss can use just the decoder for this literal. The class of
     the pending exception may reflect a failure to build the message. *)
  Theorem wp_client_read_miss_once e site u client api p iv i s w :
    val_to_Z iv i64 = Some i -> at_index s i = None -> preserves_error_classes em ->
    fntbl_entry client (impl_client_read api) -∗ fntbl_entry api (char_read_body e) -∗
    char_checks e -∗ char_shape p s -∗
    access (cr_error e) h (cr_message e) char_index_message -∗
    site_input em inner receiver owned site u (cr_set e) (cr_message e) char_index_message w -∗
    runtime w None -∗ WP call_index client p iv {{ r,
      ⌜val_to_Z r u32 = Some (max_int u32)⌝ ∗ char_shape p s ∗
      raised_post runtime (set_string errors cls char_index_message w) }}.
  Proof.
    iIntros (Hi Hmiss Hkeep) "Hclient Hapi Hchecks Hshape Haccess Hsite Hw".
    iApply (wp_forward_index _ _ _ _ i with "Hclient"); first done.
    iApply (wp_char_miss _ _ _ _ _ _ _ Hi Hmiss with "Hapi Hchecks Hshape"). iIntros "Hshape".
    iPoseProof (wp_literal_once em runtime inner receiver owned cls
      (cr_error e) h (cr_message e) char_index_message site u (cr_set e) w
      ltac:(done) Hkeep with "Haccess Hsite Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "Hout". by iFrame.
  Qed.

  Variable model : text_model W O E.

  Lemma char_error_report e site u :
    preserves_error_classes em ->
    (∀ w err after, set_string errors cls char_index_message w err after ->
      fail_text model StringIndex w err after) ->
    access (cr_error e) h (cr_message e) char_index_message -∗
    entries site u (cr_set e) -∗ char_errors model runtime e.
  Proof.
    iIntros (Hkeep Heffect) "#Haccess #Hsite !>". iIntros (w) "Hw".
    iPoseProof (wp_literal_bounded em runtime inner receiver owned cls
      (cr_error e) h (cr_message e) char_index_message site u (cr_set e) w
      ltac:(done) Hkeep with "Haccess Hsite Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hout".
    iDestruct "Hout" as (err after Hstep) "Hw".
    iExists err, after. iFrame. by iPureIntro; apply Heffect.
  Qed.

  Theorem wp_client_read_site e links site u client api :
    preserves_error_classes em ->
    (∀ w err after, set_string errors cls char_index_message w err after ->
      fail_text model StringIndex w err after) ->
    fntbl_entry client (impl_client_read api) -∗ fntbl_entry api (char_read_body e) -∗
    char_checks e -∗ char_rows model runtime receiver e links -∗
    access (cr_error e) h (cr_message e) char_index_message -∗
    entries site u (cr_set e) -∗ read_spec model runtime receiver client.
  Proof.
    iIntros (Hkeep Heffect) "Hclient Hapi Hchecks Hrows Haccess Hsite".
    iApply (wp_client_read_api with "Hclient Hapi Hchecks Hrows").
    by iApply (char_error_report with "Haccess Hsite").
  Qed.
End Diagnostic.
