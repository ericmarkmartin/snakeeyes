From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Collections Mutation
  ProbeOverride MembershipTrace.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Binary Stack Reference Status Collections Mutation.
From SnakeEyes.Examples.Collections Require Import Code SetMembership.

Section Callbacks.
  Context `{!refinedcG Σ}.
  Variable model : collection_model world nat failure.
  Variable runtime : world -> option failure -> iProp Σ.
  Variable source owned receiver : loc -> nat -> iProp Σ.

  (* One theorem covers an ordinary hit, a removal, a resize,
     reinsertion by a finalizer, and both callback failures. The
     constructor must provide the trace's initial table. *)
  Lemma wp_checked_probe client make check drop p q src w s :
    effect_at (set_call model false src) w (Returned 2%nat) (start s) ->
    fntbl_entry client (impl_client_set_new_contains check make drop) -∗
    set_new_spec model runtime source owned false make -∗
    key_spec runtime receiver tables (ContainsKey SetTable) check -∗
    decref_spec runtime owned release_table drop -∗ object_loan receiver owned wp_if_precond -∗
    live_argument source p src -∗ receiver q 4%nat -∗ runtime w None -∗
    WP call_pair client p q {{ v,
      ⌜val_to_Z v i32 = Some (encode_result bool_code (-1) (member_result s)).1⌝ ∗
      live_argument source p src ∗ receiver q 4%nat ∗
      runtime (released s) (pending (member_result s)) }}.
  Proof.
    intros Hmake. destruct (check_temporary model src w s Hmake) as [Hready Hexact].
    exact (wp_checked model runtime source owned receiver release_table tables false
      client make check drop p q src 4%nat w (member_result s) (released s) Hready Hexact).
  Qed.
End Callbacks.
