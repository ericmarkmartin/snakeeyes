From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Codecs StringFormat FormattedObjects.
From SnakeEyes.Iris Require Import Contract Effects ObjectCall Reference FormattedObjects.
From SnakeEyes.CAPI Require Import Binary Reference Exception Binding ObjectCall AsciiConversion.
Require SnakeEyes.CAPI.VaList.

Local Notation input := (loc * Qp)%type.

Definition call {A} (argument : A -> input -> loc) (api : loc) (a : input * input * A) :=
  call_pair api a.1.1.1 (argument a.2 a.1.2).

Section Formatting.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Definition direct (_ : unit) (_ : input) : iProp Σ := emp%I.
  Definition direct_call := call (λ (_ : unit) p, p.1).

  Definition format_api which api :=
    spec m runtime name direct direct which (object_binding owned (direct_call api)).

  Definition cursor (project : VaList.projection Σ) args (q : input) :=
    VaList.active project args [VaList.Ptr VaList.CString q.1].

  (* Unicode uses va_copy even on the error path. The bytes formatter
     traverses the incoming cursor itself. *)
  Definition cursor_after project which args q :=
    match which with
    | Unicode => cursor project args q
    | ByteString => VaList.spent project args
    end.

  Definition list_api project which api :=
    spec m runtime name (cursor project) (cursor_after project which) which
      (object_binding owned (call (λ args _, args) api)).

  Variable release : O -> option E -> W -> W -> Prop.
  Variable owned_error : loc -> E -> iProp Σ.

  Definition check_post p q fmt pat value w :=
    checked runtime release (optional_owned pointer_value owned_error)
      (construct m Unicode pat value) w (name p fmt ∗ name q value ∗ direct tt q)%I.

  Lemma wp_check_calls api drop take p q fmt pat value w :
    parse fmt = Some pat ->
    format_api Unicode api -∗ decref_spec runtime owned release drop -∗
    get_raised_spec runtime owned_error take -∗
    name p fmt -∗ name q value -∗ runtime w None -∗
    WP call_pair api p.1 q.1 {{ v, WP Call (Val drop) [Val v]
      {{ _, WP Call (Val take) [] {{ check_post p q fmt pat value w }} }} }}.
  Proof.
    iIntros (Hfmt) "#Hapi Hdrop Htake Hp Hq Hw".
    iPoseProof ("Hapi" $! p q tt fmt pat value w with "[//] Hp Hq [] Hw") as "H"; first done.
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iEval (rewrite get_raised_spec_equiv) in "Htake".
    iApply (run_check runtime pointer_value owned release (optional_owned pointer_value owned_error)
      (projected_binding (direct_call api) id)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      (projected_binding (λ _ : unit, Call (Val take) []) id)
      (p,q,tt) _ _ _ with "H Hdrop Htake").
  Qed.
End Formatting.
