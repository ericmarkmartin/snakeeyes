From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Warnings.
From SnakeEyes.Iris Require Import Contract Warnings.
From SnakeEyes.CAPI Require Import Ssize Reference Exception CString Status Binding.

Section Warnings.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : warning_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable exception_ref : loc -> E -> iProp Σ.
  Local Notation ptr := (loc * Qp)%type.

  Definition input (p : ptr) := cstring_fraction p.1 p.2.
  Definition integer v n := val_to_Z v i32 = Some n.
  Definition level v n := val_to_Z v ssize_t = Some n.

  Definition warn_entry (api : loc) : binding Σ (loc * ptr * val) (api_result unit E) :=
    int_binding status_code (λ a : loc * ptr * val,
      Call (Val api) [Val a.1.1; Val a.1.2.1; Val a.2]).

  Definition warn_api api :=
    warn_spec model runtime (live_argument receiver) input level (warn_entry api).

  Definition explicit_call (api : loc) (a : loc * ptr * ptr * val * ptr * loc) :=
    let '(c,p,f,v,m,r) := a in
    Call (Val api) [Val c; Val p.1; Val f.1; Val v; Val m.1; Val r].

  Definition explicit_api api :=
    explicit_spec model runtime (live_argument receiver) input optional_cstring_fraction
      integer (int_binding status_code (explicit_call api)).

  Definition capture :=
    captured model runtime input (exception_reference exception_ref).

  Lemma wp_capture_start api take p msg w :
    warn_api api -∗ get_raised_spec runtime exception_ref take -∗
    input p msg -∗ runtime w None -∗
    WP Call (Val api) [Val NULL_loc; Val p.1; Val (i2v 1 ssize_t)] {{ _,
      WP Call (Val take) [] {{ capture p msg w }} }}.
  Proof.
    iIntros "Hapi Htake Hp Hw".
    iEval (rewrite get_raised_spec_equiv) in "Htake".
    iPoseProof (run_capture model runtime (live_argument receiver) input level
      (Iris.Reference.optional_owned pointer_value exception_ref) (warn_entry api)
      (projected_binding (λ _ : unit, Call (Val take) []) id)
      NULL_loc p (i2v 1 ssize_t) msg w eq_refl with "Hapi Htake [] Hp Hw")
      as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "H". iDestruct "H" as (out) "[_ $]".
  Qed.
End Warnings.
