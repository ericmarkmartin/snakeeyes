From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Modules ImportCache AddThenGet.
From SnakeEyes.Iris Require Import Contract OptionalTemporary.
From SnakeEyes.CAPI Require Import Unary Binary Binding Reference AsciiConversion
  ObjectCall OptionalObject ImportCache WithTemporary NextTemporary.

Section Pair.
  Context `{!refinedcG Σ} {W O P E : Type}.
  Variable add read : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation release := (release_value (module_ops add)).

  Definition services client make invoke drop : iProp Σ :=
    (fntbl_entry client (next_temporary make invoke drop) ∗ ref_api add runtime owned make ∗
     get_api read runtime receiver owned invoke ∗ decref_spec runtime owned release drop ∗
     test_objects owned)%I.

  Definition post p q bytes key w v :=
    (name p bytes ∗ receiver q key ∗ ∃ out last,
      ⌜add_then_get add read bytes key w out last⌝ ∗
      optional_ref owned (encode_result id None out).1 v ∗ runtime last (pending out))%I.

  Theorem wp_pair client make invoke drop p q bytes key w :
    services client make invoke drop -∗ name p bytes -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p.1 q {{ post p q bytes key w }}.
  Proof.
    iIntros "(Hfn & Hadd & Hget & Hdrop & Htest) Hp Hq Hw".
    iApply (wp_next_temporary client make invoke drop p.1 q _ with "Hfn").
    iPoseProof (run_pair runtime name receiver pointer_value owned wp_if_precond release
      (add_bytes add true) (get_module read) (projected_binding (from_bytes make) id)
      (projected_binding (call_ptr invoke) id)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt)) p q bytes key w
      with "Hadd Hget Hdrop Htest Hp Hq Hw") as "H".
    iExact "H".
  Qed.
End Pair.
