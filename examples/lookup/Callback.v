From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup LookupProgram ProxyCallback.
From SnakeEyes.CAPI Require Import Binary Status Reference Lookup.
From SnakeEyes.Examples.Lookup Require Import Code Proof Filtered Proxy.

(* The same computed answers specialize the generated wrappers and the
   logical implementation. The C boundary supplies its own API proofs. *)
Section Callbacks.
  Context `{!refinedcG Σ}.
  Variable runtime : world -> option obj -> iProp Σ.
  Variable receiver owned : loc -> obj -> iProp Σ.
  Variable unicode : world -> obj -> Prop.
  Variable client api p q : loc.
  Variable x k : obj.
  Variable w : world.
  Local Notation semantics := (model program).

  Lemma wp_callback_get :
    let answer := read program x k w in
    fntbl_entry client (impl_client_item api) -∗
    get_spec semantics runtime receiver owned unicode Item api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗
      new_ref_result runtime owned answer.1 answer.2 v }}.
  Proof.
    exact (wp_item_at semantics runtime receiver owned unicode client api p q x k w
      _ _ (read_at program x k w)).
  Qed.

  Lemma wp_callback_lookup :
    let answer := optional program x k w in
    fntbl_entry client (impl_client_optional_item api) -∗
    optional_spec semantics runtime receiver owned unicode Item api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗
      let '(value,err) := encode_result id None answer.1 in
      optional_ref owned value v ∗ runtime answer.2 err }}.
  Proof.
    exact (wp_optional_item_at semantics runtime receiver owned unicode client api p q x k w
      _ _ (optional_at program x k w)).
  Qed.

  Lemma wp_callback_presence policy :
    let answer := check program policy x k w in
    fntbl_entry client (presence_client Item policy api) -∗
    presence_spec semantics runtime receiver unicode Item policy api -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q k ∗
      int_result runtime bool_code answer.1 answer.2 v }}.
  Proof.
    intros answer.
    apply (wp_presence_finish semantics runtime receiver unicode client api p q x k w
      Item policy _ _ _ _ I (optional_at program x k w)).
    rewrite /answer /check. destruct (optional program x k w). apply finish_at.
  Qed.
End Callbacks.
