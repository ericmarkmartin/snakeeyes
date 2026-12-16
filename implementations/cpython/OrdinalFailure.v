From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Errors FormattedErrors Metadata.
From SnakeEyes.CAPI Require Import Unary Reference Errors.
From SnakeEyes.CPython Require Import DiagnosticServices DiagnosticLiteral
  UnicodeOrdinal OrdinalApi UnicodeDiagnostic.
From SnakeEyes.Examples.Text Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ordinal_message := ascii "chr() arg not in range(0x110000)".

Section Failure.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable cls : O.
  Variable h : loc.
  Local Notation errors := (exceptions_api em).
  Local Notation access := (literal_access errors runtime inner receiver cls).
  Local Notation entries := (site_entries em inner receiver owned).

  (* Invalid arguments return before calling the character constructor.
     The actual exception may come from building the diagnostic itself. *)
  Theorem wp_client_bad_ordinal_once o s e client api v n w :
    val_to_Z v i32 = Some n -> ¬ 0 ≤ n ≤ 1114111 -> preserves_error_classes em ->
    fntbl_entry client (impl_client_ordinal api) -∗ fntbl_entry api (ordinal_body o) -∗
    access (ord_error o) h (ord_message o) ordinal_message -∗ site_input em inner receiver owned s e (ord_set o)
      (ord_message o) ordinal_message w -∗
    runtime w None -∗ WP Call (Val client) [Val v] {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗
      raised_post runtime (set_string errors cls ordinal_message w) }}.
  Proof.
    iIntros (Hv Hbad Hkeep) "Hclient Hapi Haccess Hsite Hw".
    iApply (wp_forward_scalar i32 _ _ _ n with "Hclient"); first done.
    iApply (wp_PyUnicode_FromOrdinal _ _ _ _ _ Hv with "Hapi").
    rewrite /ordinal_route decide_False; last done.
    iPoseProof (wp_literal_once em runtime inner receiver owned cls
      (ord_error o) h (ord_message o) ordinal_message s e (ord_set o) w
      ltac:(done) Hkeep with "Haccess Hsite Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). by iIntros (r) "$".
  Qed.

  Theorem wp_client_bad_ordinal o s e client api v n w :
    val_to_Z v i32 = Some n -> ¬ 0 ≤ n ≤ 1114111 -> preserves_error_classes em ->
    fntbl_entry client (impl_client_ordinal api) -∗ fntbl_entry api (ordinal_body o) -∗
    access (ord_error o) h (ord_message o) ordinal_message -∗ entries s e (ord_set o) -∗
    runtime w None -∗ WP Call (Val client) [Val v] {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗
      raised_post runtime (set_string errors cls ordinal_message w) }}.
  Proof.
    iIntros (Hi Hbad Hkeep) "Hclient Hapi Haccess Hsite Hw".
    iApply (wp_client_bad_ordinal_once _ _ _ _ _ _ _ _ Hi Hbad Hkeep
      with "Hclient Hapi Haccess [Hsite] Hw").
    by iApply site_for_input.
  Qed.

  Lemma ordinal_report (model : text_model W O E) o s e :
    preserves_error_classes em ->
    (∀ w err after, set_string errors cls ordinal_message w err after ->
      fail_text model BadOrdinal w err after) ->
    access (ord_error o) h (ord_message o) ordinal_message -∗ entries s e (ord_set o) -∗
    value_error model runtime o.
  Proof.
    iIntros (Hkeep Heffect) "#Haccess #Hsite !>". iIntros (w) "Hw".
    iPoseProof (wp_literal_bounded em runtime inner receiver owned cls
      (ord_error o) h (ord_message o) ordinal_message s e (ord_set o) w
      ltac:(done) Hkeep with "Haccess Hsite Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "Hout".
    iDestruct "Hout" as (err after Hstep) "Hw".
    iExists err, after. iFrame. by iPureIntro; apply Heffect.
  Qed.
End Failure.
