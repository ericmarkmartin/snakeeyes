From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result StringFormat FormattedErrors.
From SnakeEyes.Iris Require Import Contract Reference FormattedErrors.
From SnakeEyes.CAPI Require Import Ternary Reference Exception Ssize Status Binding
  AsciiConversion Raise.
Require SnakeEyes.CAPI.FormattedObjects.

Local Notation input := (loc * Qp)%type.

Definition format_call {A} (argument : A -> input -> loc) (api : loc)
    (a : loc * input * input * A) :=
  let '(h,p,q,args) := a in call_three api h (val_of_loc p.1) (argument args q).

Definition direct_call := format_call (λ (_ : unit) q, q.1).

Definition warning_call (api : loc) (a : loc * val * input * input) :=
  let '(h,level,p,q) := a in Call (Val api) [Val h; Val level; Val p.1; Val q.1].

Section Errors.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : error_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable owned_error : loc -> E -> iProp Σ.

  Definition present h cls := live_argument receiver h (Some cls).

  Definition error_api api :=
    error_spec m runtime present name FormattedObjects.direct (null_binding (direct_call api)).

  Definition list_api project api :=
    error_spec m runtime present name (FormattedObjects.cursor project)
      (null_binding (format_call (λ args _, args) api)).

  Definition capture h p q cls :=
    captured m runtime present name FormattedObjects.direct
      (optional_owned pointer_value owned_error) h p q tt cls.

  Lemma wp_capture_calls api take h p q cls fmt pat value saved w :
    parse fmt = Some pat ->
    error_api api -∗ get_raised_spec runtime owned_error take -∗
    present h cls -∗ name p fmt -∗ name q value -∗ runtime w saved -∗
    WP call_three api h (val_of_loc p.1) q.1 {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗
      WP Call (Val take) [] {{ capture h p q cls fmt pat value saved w }} }}.
  Proof.
    iIntros (Hfmt) "Hapi Htake Hh Hp Hq Hw".
    iEval (rewrite get_raised_spec_equiv) in "Htake".
    iPoseProof (run_capture m runtime present name FormattedObjects.direct
      (optional_owned pointer_value owned_error) (null_binding (direct_call api))
      (projected_binding (λ _ : unit, Call (Val take) []) id)
      h p q tt cls fmt pat value saved w Hfmt with "Hapi Htake [Hh Hp Hq] Hw") as "H".
    { rewrite /inputs. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (u) "[$ $]".
  Qed.
End Errors.

Section Warnings.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : warning_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable owned_error : loc -> E -> iProp Σ.

  Definition warning_api which api :=
    warning_spec m runtime (live_argument receiver) name index_value which
      (int_binding status_code (warning_call api)).

  Definition warning_result :=
    warning_error m runtime name (optional_owned pointer_value owned_error).

  Lemma wp_warning_calls api take p q fmt pat value w :
    parse fmt = Some pat ->
    warning_api WarnFormat api -∗ get_raised_spec runtime owned_error take -∗
    name p fmt -∗ name q value -∗ runtime w None -∗
    WP Call (Val api) [Val NULL_loc; Val (i2v 1 ssize_t); Val p.1; Val q.1] {{ _,
      WP Call (Val take) [] {{ warning_result p q fmt pat value w }} }}.
  Proof.
    iIntros (Hfmt) "Hapi Htake Hp Hq Hw".
    iEval (rewrite get_raised_spec_equiv) in "Htake".
    iPoseProof (run_warning_error m runtime (live_argument receiver) name index_value
      (optional_owned pointer_value owned_error) (int_binding status_code (warning_call api))
      (projected_binding (λ _ : unit, Call (Val take) []) id) NULL_loc (i2v 1 ssize_t)
      p q fmt pat value w eq_refl Hfmt with "Hapi Htake [] Hp Hq Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out) "[_ $]".
  Qed.
End Warnings.
