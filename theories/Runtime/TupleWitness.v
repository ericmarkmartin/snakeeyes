From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Indexed Construction Result FallibleBuild
  SequenceStorage SequenceProducts OccupiedTuple TupleObservation.

Local Open Scope Z_scope.

Section Witness.
  Context `{Countable Id} {E : Type}.
  Variable effects : sequence_effects Id E.
  Local Notation model := (storage_construction effects).
  Local Notation hdr := (fresh_header effects TuplePayload).
  Local Notation hole := (one_hole effects).
  Implicit Types (w mid last after : sequence_world Id) (x y old k : Id).

  (* The observer borrows the containing tuple and a caller cell. It
     owns neither. Its only strong edge is to its class. *)
  Definition with_observer w old k :=
    SequenceWorld (<[old := Some (ObjectRecord k Ordinary ∅ [])]> (sequence_heap w)) (payloads w).

  (* The callback reads the new item before returning. Its other
     effects may affect the world, but publication requires that the
     initialized row still belongs to the builder. *)
  Definition witnessed w k y x after :=
    ∃ old last,
      sequence_heap w !! old = None ∧ old ≠ x ∧ old ≠ y ∧ is_class (sequence_heap w) k ∧
      observed_replacement effects (with_observer w old k) x old y last ∧
      payloads last !! x = Some (hdr, PrivateSlots TuplePayload [Some y]) ∧
      after = copied effects last TuplePayload x [y].

  Definition witness_step w k y x mid (out : api_result unit E) after :=
    mid = hole w x ∧
    match out with
    | Returned tt => witnessed w k y x after
    | Raised e => on_build_error effects AllocationFailed mid e after
    end.

  (* A vacant private allocation has no published identity. Dropping it
     undoes just that allocation in the world left by the failed step. *)
  Definition withdraw kind x n mid after := begin_build effects kind n after x mid.

  Definition tuple_witness w k y :=
    fallible_build model withdraw (witness_step w k y) TuplePayload [y] w.

  Lemma create_hole w x :
    sequence_heap w !! x = None -> is_class (sequence_heap w) (family_class effects TuplePayload) ->
    create model TuplePayload 1 w (Returned x) (hole w x).
  Proof. intros. constructor; first lia. by split. Qed.

  Lemma witness_returned w k y x after :
    tuple_witness w k y (Returned x) after <->
    sequence_heap w !! x = None ∧ is_class (sequence_heap w) (family_class effects TuplePayload) ∧
    witnessed w k y x after.
  Proof.
    unfold tuple_witness. rewrite build_returned. split.
    - intros (mid & Hcreate & [_ Hstep] & _). inversion Hcreate as [obj state _ Hstart| |]; subst.
      by destruct Hstart as (Hfresh & Hcls & _).
    - intros (Hfresh & Hcls & Hstep). exists (hole w x). split; first by apply create_hole.
      split; first by split.
      destruct Hstep as (old & last & _ & _ & _ & _ & _ & _ & ->).
      by apply stored_contents, copied_values.
  Qed.

  Lemma witness_raised w k y e after :
    tuple_witness w k y (Raised e) after <->
    on_build_error effects AllocationFailed w e after ∨
    ∃ x, sequence_heap w !! x = None ∧ is_class (sequence_heap w) (family_class effects TuplePayload) ∧
      on_build_error effects AllocationFailed (hole w x) e (hole after x) ∧
      sequence_heap after !! x = None ∧ is_class (sequence_heap after) (family_class effects TuplePayload).
  Proof.
    unfold tuple_witness. rewrite build_raised. split.
    - intros [Hcreate|(x & mid & last & Hcreate & [-> Herr] & Hwithdraw)].
      + left. change (create model TuplePayload 1 w (Raised e) after) in Hcreate.
        inversion Hcreate; subst; [lia|done].
      + destruct Hwithdraw as (Ha & Hk & ->). right. exists x.
        inversion Hcreate as [obj state _ Hstart| |]; subst.
        destruct Hstart as (Hfresh & Hcls & _). by repeat split.
    - intros [Herr|(x & Hfresh & Hcls & Herr & Ha & Hk)].
      + left. apply NoSpace; [lia|done].
      + right. exists x, (hole w x), (hole after x).
        split; first by apply create_hole. split; first by split. by split.
  Qed.
End Witness.
