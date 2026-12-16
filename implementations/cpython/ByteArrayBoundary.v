From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Errors FormattedErrors Metadata.
From SnakeEyes.CAPI Require Import Indexed Reference Errors.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReserveHeap InitReserve
  DiagnosticServices DiagnosticLiteral UnicodeSized UnicodeString UnicodeDiagnostic
  ByteArrayNewFrame ByteArrayNewGuard.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition negative_array_message := ascii "Negative size passed to PyByteArray_FromStringAndSize".

Section Boundary.
  Context `{!refinedcG Σ}.

  Definition array_failure api src v (Err : iProp Σ) :=
    (WP call_index api src v {{ r, ⌜val_to_loc r = Some NULL_loc⌝ ∗ Err }})%I.

  Lemma wp_array_maximum e api src v env c pool t interp cls mt w :
    val_to_Z v i64 = Some (max_int i64) ->
    fntbl_entry api (array_new_body e) -∗
    recovery_entries env c pool (an_oom e) -∗ reserve_heap env c pool t interp cls mt w None -∗
    array_failure api src v (recovered env c pool t interp cls mt w).
  Proof.
    iIntros (Hv) "Hfn Hoom Hw".
    iApply (wp_array_new_guard _ _ _ _ _ _ Hv with "Hfn").
    iPoseProof (wp_PyErr_NoMemory_reserve with "Hoom Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "[-> Hw]". iFrame. by rewrite val_to_of_loc.
  Qed.

  Context {W O E : Type}.
  Variable em : error_format W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation model := (exceptions_api em).

  Theorem wp_array_negative e s codec api src v n w cls h :
    val_to_Z v i64 = Some n -> n < 0 -> preserves_error_classes em ->
    fntbl_entry api (array_new_body e) -∗
    literal_access model runtime inner receiver cls (an_system e) h (an_negative e)
      negative_array_message -∗
    site_input em inner receiver owned s codec (an_set e) (an_negative e) negative_array_message w -∗
    runtime w None -∗
    array_failure api src v (raised_post runtime (set_string model cls negative_array_message w)).
  Proof.
    iIntros (Hv Hneg Hkeep) "Hfn Haccess Hsite Hw".
    iApply (wp_array_new_guard _ _ _ _ _ _ Hv with "Hfn").
    rewrite bool_decide_true; last done.
    have Hsize : character_count negative_array_message ≤ max_int i64 by done.
    iPoseProof (wp_literal_once em runtime inner receiver owned cls (an_system e) h (an_negative e)
      negative_array_message s codec (an_set e) w Hsize Hkeep with "Haccess Hsite Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "Herr". iFrame. by rewrite val_to_of_loc.
  Qed.
End Boundary.
