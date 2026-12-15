From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed SequenceStorage.
From SnakeEyes.CAPI Require Import Slices.

(* A one-call success premise, for instance for a three-element list
   whose capacity is four. It makes no totality assumption about
   deletion, allocation or resizing on any other list. *)
Section Tail.
  Context `{Countable Id, !refinedcG Σ}.
  Variable runtime : sequence_world Id -> option loc -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable splice : loc.
  Variable x a b : Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.

  Definition shortened := put_payload w x header (Published ListPayload [a;b]).

  Definition delete_tail : iProp Σ :=
    (∀ p iv j, ⌜val_to_Z iv ssize_t = Some 2%Z⌝ -∗
      ⌜val_to_Z j ssize_t = Some 3%Z⌝ -∗ receiver p x -∗ runtime w None -∗
      WP Call (Val splice) (Val <$> slice_set_args p iv j NULL_loc)
        {{ v, ⌜val_to_Z v i32 = Some 0%Z⌝ ∗ receiver p x ∗ runtime shortened None }})%I.

  Definition pop_self : effect (sequence_world Id) Id loc :=
    λ before out after, before = w ∧ out = Returned x ∧ after = shortened.

  Lemma shortened_items :
    storage_contents ListPayload shortened x = Some [a;b].
  Proof.
    by rewrite /storage_contents /shortened /put_payload /= lookup_insert decide_True.
  Qed.
End Tail.
