From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Floating NumberFloat
  FloatSceneGraph FloatGraph FloatDispatch FloatReentry.
From SnakeEyes.Iris Require Import Ownership GraphEdit.
From SnakeEyes.CAPI Require Import Unary Reference Exception Floating NumberFloat.
From SnakeEyes.Examples.Floating Require Import Code Dispatch.

Section Client.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (edit_state γ FloatSceneGraph.heap η).
  Local Notation p := (profile reenter).

  Variable loan : loc -> nat -> iProp Σ.
  Variable decode : val -> option atom.
  Variable exception_type : scene -> nat -> loc.
  Local Notation contract := (double_spec p current loan decode).
  Local Notation post := (double_result p current decode).

  Theorem wp_source m client api q :
    fntbl_entry client (impl_client_float_value api) -∗ contract api -∗
    loan q source -∗ current (start m) None -∗
    WP call_ptr client q {{ v, loan q source ∗ post (raw_answer m) (raw_end m) v }}.
  Proof.
    exact (wp_known_value p current loan decode client api q source (start m)
      (raw_answer m) (raw_end m) (proj2 (source_result m))).
  Qed.

  (* All modes use the same opaque value. The pending error alone
     distinguishes a nested failure from a returned -1.0. *)
  Theorem wp_sentinel m client api q :
    fntbl_entry client (impl_client_float_value api) -∗ contract api -∗
    loan q source -∗ current (start m) None -∗ WP call_ptr client q
      {{ v, loan q source ∗ ⌜represents decode v MinusOne⌝ ∗
        current (raw_end m) (pending (raw_answer m)) }}.
  Proof. destruct m; apply wp_source. Qed.

  Theorem wp_probe m client occurred api q :
    fntbl_entry client (impl_client_float_error occurred api) -∗
    contract api -∗ occurred_spec current exception_type occurred -∗
    loan q source -∗ current (start m) None -∗ WP call_ptr client q
      {{ v, loan q source ∗
        ⌜indicator_value exception_type (raw_end m) (pending (raw_answer m)) v⌝ ∗
        current (raw_end m) (pending (raw_answer m)) }}.
  Proof.
    exact (wp_known_probe p current loan decode exception_type client occurred api q source
      (start m) (raw_answer m) (raw_end m) (proj2 (source_result m))).
  Qed.

  Theorem wp_subclass client api q w :
    fntbl_entry client (impl_client_float_value api) -∗ contract api -∗
    loan q FloatSceneGraph.strict -∗ current w None -∗
    WP call_ptr client q {{ v, loan q FloatSceneGraph.strict ∗
      ⌜represents decode v MinusOne⌝ ∗ current w None }}.
  Proof.
    exact (wp_known_value p current loan decode client api q FloatSceneGraph.strict w
      (Returned MinusOne) w (proj1 (strict_dispatch w))).
  Qed.

  Theorem wp_overflow client api q w :
    fntbl_entry client (impl_client_float_value api) -∗ contract api -∗
    loan q huge -∗ current w None -∗
    WP call_ptr client q {{ v, loan q huge ∗ ⌜represents decode v MinusOne⌝ ∗
      current (huge_end w) (Some overflow) }}.
  Proof.
    exact (wp_known_value p current loan decode client api q huge w
      (Raised overflow) (huge_end w) (proj1 (huge_result w))).
  Qed.
End Client.
