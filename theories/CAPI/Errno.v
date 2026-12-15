From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text AsciiConversion Errno.
From SnakeEyes.Iris Require Import Contract Errno.
From SnakeEyes.CAPI Require Import Unary Binary Reference Exception CString Binding Raise AsciiConversion.

Section Errno.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : errno_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable errno : Z -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable owned_exception : loc -> E -> iProp Σ.

  Definition plain_api (api : loc) :=
    plain_spec model runtime errno receiver (null_binding (call_ptr api)).

  Definition filename_api (api : loc) :=
    filename_spec model runtime errno receiver optional_cstring_fraction
      (null_binding (λ p : loc * (loc * Qp), call_pair api p.1 p.2.1)).

  Definition path_api (api : loc) :=
    path_spec model runtime errno receiver (live_argument receiver)
      (null_binding (λ p : loc * loc, call_pair api p.1 p.2)).

  Definition pair_api (api : loc) :=
    pair_spec model runtime errno receiver (live_argument receiver)
      (null_binding (λ p : loc * loc * loc, Call (Val api) [Val p.1.1; Val p.1.2; Val p.2])).

  Variable erange : Z.
  Definition capture :=
    conversion_post model runtime errno receiver erange name (exception_reference owned_exception).

  Lemma wp_conversion_start scan api take p input h cls old w :
    overflow (parse long_half SignedLong 10 input) = true ->
    parse_api errno erange SignedLong scan -∗ plain_api api -∗
    get_raised_spec runtime owned_exception take -∗
    name p input -∗ receiver h cls -∗ errno old -∗ runtime w None -∗
    WP Call (Val scan) [Val p.1; Val NULL_loc; Val (i2v 10 i32)] {{ _,
      WP call_ptr api h {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗
        WP Call (Val take) [] {{ capture p input h cls w }} }} }}.
  Proof.
    iIntros (Hover) "Hscan Hapi Htake Hp Hh Herr Hw".
    iEval (rewrite get_raised_spec_equiv) in "Htake".
    iPoseProof (run_conversion model runtime errno receiver long_half erange
      name slot written radix (Iris.Reference.optional_owned pointer_value owned_exception)
      (entry SignedLong scan) (null_binding (call_ptr api))
      (projected_binding (λ _ : unit, Call (Val take) []) id)
      p input (i2v 10 i32) h cls old w
      with "Hscan Hapi Htake Hp Hh Herr Hw") as "Hcall"; [done|done|].
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (n) "[_ Hapi]".
    iApply (wp_wand with "Hapi"). iIntros (z) "H".
    iDestruct "H" as (u) "[$ $]".
  Qed.
End Errno.
