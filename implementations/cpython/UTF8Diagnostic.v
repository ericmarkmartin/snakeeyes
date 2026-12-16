From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Representation Errors FormattedErrors.
From SnakeEyes.CAPI Require Import Indexed Reference Errors.
From SnakeEyes.CPython Require Import DiagnosticServices DiagnosticLiteral
  UnicodeSized UnicodeString UnicodeDiagnostic UnicodeSizeError UnicodeOrdinal OrdinalFailure
  UTF8Frame UTF8ASCII UTF8Final.
Require SnakeEyes.Examples.Codecs.Code SnakeEyes.Examples.Text.Code.

Local Open Scope Z_scope.

Lemma checked_ascii bytes :
  forallb (λ n, (0 <=? n) && (n <? 128)) bytes = true -> Forall ascii_range bytes.
Proof.
  rewrite forallb_forall List.Forall_forall. intros H b Hb.
  specialize (H b Hb). rewrite andb_true_iff Z.leb_le Z.ltb_lt in H. done.
Qed.

Lemma ascii_ordinal_message : Forall ascii_range ordinal_message.
Proof. apply checked_ascii. vm_compute. done. Qed.

Lemma ascii_size_message n : Forall ascii_range (size_message n).
Proof. apply checked_ascii. rewrite /size_message. destruct (decide (n < 0)); vm_compute; done. Qed.

Section Diagnostic.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation model := (exceptions_api em).
  Local Notation codec := (message_codec model).

  Definition ascii_site s u api e core rt p data w :=
    string_site_with em inner receiver owned s u api
      (ascii_input codec inner owned e (str_stateful u) core rt p data w).

  Lemma ascii_site_input s u api e core rt p data w :
    ascii_codec_effect codec -> Forall ascii_range data ->
    ascii_site s u api e core rt p data w -∗
    site_input em inner receiver owned s u api p data w.
  Proof.
    iIntros (Heffect Hbytes) "($ & $ & $ & $ & $ & Hinput)".
    by iApply (ascii_input_final with "Hinput").
  Qed.

  Variable cls : O.
  Variable h : loc.
  Local Notation access := (literal_access model runtime inner receiver cls).

  (* All three diagnostics have fixed, bounded ASCII inputs. Only the
     allocator and scanner for that message are needed by the worker. *)
  Theorem wp_client_ordinal_ascii o s u e client api core rt v n w :
    val_to_Z v i32 = Some n -> ¬ 0 ≤ n ≤ 1114111 -> preserves_error_classes em ->
    ascii_codec_effect codec ->
    fntbl_entry client (Examples.Text.Code.impl_client_ordinal api) -∗
    fntbl_entry api (ordinal_body o) -∗
    access (ord_error o) h (ord_message o) ordinal_message -∗
    ascii_site s u (ord_set o) e core rt (ord_message o) ordinal_message w -∗
    runtime w None -∗ WP Call (Val client) [Val v] {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗
      raised_post runtime (set_string model cls ordinal_message w) }}.
  Proof.
    iIntros (Hv Hbad Hkeep Heffect) "Hclient Hapi Haccess Hsite Hw".
    iApply (wp_client_bad_ordinal_once em runtime inner receiver owned cls h o s u
      client api v n w Hv Hbad Hkeep with "Hclient Hapi Haccess [Hsite] Hw").
    by iApply (ascii_site_input _ _ _ _ _ _ _ _ _ Heffect ascii_ordinal_message with "Hsite").
  Qed.

  Theorem wp_client_size_ascii sized s u e client api core rt p iv n w :
    val_to_Z iv ssize_t = Some n -> n < 0 ∨ (p = NULL_loc ∧ n > 0) ->
    preserves_error_classes em -> ascii_codec_effect codec ->
    fntbl_entry client (Examples.Codecs.Code.impl_client_sized_unicode api) -∗
    fntbl_entry api (sized_body sized) -∗
    access (us_system sized) h (size_literal sized n) (size_message n) -∗
    ascii_site s u (us_set sized) e core rt (size_literal sized n) (size_message n) w -∗
    runtime w None -∗ WP call_index client p iv {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗
      raised_post runtime (set_string model cls (size_message n) w) }}.
  Proof.
    iIntros (Hi Hbad Hkeep Heffect) "Hclient Hapi Haccess Hsite Hw".
    iApply (wp_client_unicode_size_failure_once em runtime inner receiver owned cls h s u sized
      client api p iv n w Hi Hbad Hkeep with "Hclient Hapi Haccess [Hsite] Hw").
    by iApply (ascii_site_input _ _ _ _ _ _ _ _ _ Heffect (ascii_size_message n) with "Hsite").
  Qed.
End Diagnostic.
