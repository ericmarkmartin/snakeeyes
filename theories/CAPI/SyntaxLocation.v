From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text SourceLine SyntaxLocation.
From SnakeEyes.Iris Require Import Contract SyntaxLocation.
From SnakeEyes.CAPI Require Import Reference CString Exception Binding.

Section Syntax.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable src : source_model W O E.
  Variable model : location_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable exception_ref : loc -> E -> iProp Σ.
  Local Notation ptr := (loc * Qp)%type.

  Definition integer v n := val_to_Z v i32 = Some n.

  Definition line_call (api : loc) (a : ptr * val) :=
    Call (Val api) [Val a.1.1; Val a.2].

  Definition program_api api :=
    program_spec src runtime optional_cstring_fraction integer (optional_ref owned)
      (projected_binding (line_call api) id).

  Definition location_entry api : binding Σ (ptr * val) unit :=
    projected_binding (line_call api) (λ _, tt).

  Definition location_api api :=
    location_spec model runtime optional_cstring_fraction integer (location_entry api).

  Definition column_api (api : loc) :=
    column_spec model runtime optional_cstring_fraction integer
      (projected_binding (λ a : ptr * val * val,
         Call (Val api) [Val a.1.1.1; Val a.1.2; Val a.2]) (λ _, tt)).

  Lemma wp_no_line api p v raw line w :
    integer v line -> raw = None \/ line <= 0 ->
    program_api api -∗ optional_cstring_fraction p raw -∗ runtime w None -∗
    WP line_call api (p,v) {{ z, optional_cstring_fraction p raw ∗
      ⌜val_to_loc z = Some NULL_loc⌝ ∗ ∃ after,
        ⌜program_text src raw line w None None after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hv Habsent) "Hapi Hp Hw".
    by iApply (run_no_line src runtime optional_cstring_fraction integer (optional_ref owned)
      (projected_binding (line_call api) id) p v raw line w Hv Habsent with "Hapi Hp Hw").
  Qed.

  Definition result :=
    captured model runtime optional_cstring_fraction (exception_reference exception_ref).

  Lemma wp_capture_start api take p raw w e :
    usable model raw w e ->
    location_api api -∗ get_raised_spec runtime exception_ref take -∗
    optional_cstring_fraction p raw -∗ runtime w (Some e) -∗
    WP line_call api (p, i2v 1 i32) {{ _, WP Call (Val take) [] {{ result p raw w e }} }}.
  Proof.
    iIntros (Hsafe) "Hapi Htake Hp Hw".
    iEval (rewrite get_raised_spec_equiv) in "Htake".
    by iApply (run_capture model runtime optional_cstring_fraction integer
      (Iris.Reference.optional_owned pointer_value exception_ref) (location_entry api)
      (projected_binding (λ _ : unit, Call (Val take) []) id)
      p raw (i2v 1 i32) w e eq_refl Hsafe with "Hapi Htake Hp Hw").
  Qed.
End Syntax.
