From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Payload UnicodeSized UnicodeMaximum UnicodeJoinFrame
  UnicodeJoinProbe UnicodeJoinAllocate UnicodeJoinMaximum UnicodeJoinCopy.

Local Open Scope Z_scope.

Section Join.
  Context `{!refinedcG Σ}.
  Implicit Types (n m : nat) (R : iProp Σ) (K : loc -> iProp Σ).

  Definition uj_report e R :=
    (WP text_set (uj_set e) (uj_overflow e) (uj_message e) {{ _, R }})%I.

  (* The overflow arm need not have access to a maximum, an allocator
     or the payload of either string. *)
  Definition uj_measure e p q R (more : nat -> nat -> iProp Σ) :=
    (∃ P n m, reads_size P (call_ptr (uj_length e) p) (Z.of_nat n) ∗
      reads_size P (call_ptr (uj_length e) q) (Z.of_nat m) ∗ P ∗
      (P -∗ if decide (Z.of_nat (n + m) > max_int i64)
             then uj_report e R else more n m))%I.

  (* The append path can supply a release and store in K. Concatenation
     passes the output to its caller immediately after both copies. *)
  Definition uj_fresh e p q n m R K :=
    (∃ P c d failure success,
      uj_value P (call_ptr (uj_max e) p) u32 (class_limit c) ∗
      uj_value P (call_ptr (uj_max e) q) u32 (class_limit d) ∗ P ∗
      uj_allocate (uj_new e) (Z.of_nat (n + m)) (join_class c d) failure success ∗
      ((P -∗ failure -∗ R) ∧
        (∀ r, ⌜r ≠ NULL_loc⌝ -∗ P -∗ success r -∗ uj_both e r p q n m (K r))))%I.
End Join.
