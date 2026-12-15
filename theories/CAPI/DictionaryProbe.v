From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Dictionary Mutation HashProbe TableLookup.
From SnakeEyes.CAPI Require Import Binary Binding Reference Keyed Dictionary.
Require SnakeEyes.Iris.DictionaryProbe.

Section Legacy.
  Context `{!refinedcG Σ} {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O P E maximum.
  Variable data : table_model W O E.
  Variable is_key_error : E -> bool.
  Variable report clear : E -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Local Notation tables := (probed_dictionary m data is_key_error report clear).
  Local Notation legacy := (legacy_get m is_key_error report clear).

  (* A specialization of PyDict_GetItem for runtimes that distinguish
     hash and comparison KeyError when handling suppressed errors. *)
  Definition legacy_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x key w, ⌜dictionary tables w x⌝ -∗
      receiver p x -∗ receiver q key -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p x ∗ receiver q key ∗
        borrow_result runtime live address (legacy x key w) v }})%I.

  Lemma legacy_spec_equiv api :
    legacy_spec api ⊣⊢ Iris.DictionaryProbe.observed data runtime receiver pointer_value
      live address legacy (projected_binding (key_expr api) id).
  Proof.
    exact (borrow_keyed_equiv runtime receiver receiver (λ w x (_ : O), dictionary tables w x)
      live address legacy api).
  Qed.

  Lemma legacy_get_item api :
    legacy_spec api -∗ dict_get_spec tables runtime receiver live address Suppress api.
  Proof.
    rewrite legacy_spec_equiv dict_get_spec_equiv.
    exact (Iris.DictionaryProbe.legacy_public m data is_key_error report clear runtime
      receiver pointer_value live address (projected_binding (key_expr api) id)).
  Qed.
End Legacy.
