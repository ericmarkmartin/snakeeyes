From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Ssize.
From SnakeEyes.CPython Require Import ReserveCells ArrayCopy StackUnpackFrame StackUnpackMask.

Local Open Scope Z_scope.

Record su_row := KeywordRow {
  sr_key : loc; sr_value : loc; sr_string : bool
}.

Definition su_valid (xs : list su_row) := forallb sr_string xs.

Lemma su_valid_last xs x : su_valid (xs ++ [x]) = (su_valid xs && sr_string x)%bool.
Proof. rewrite /su_valid forallb_app /=. by rewrite andb_true_r. Qed.

Definition su_next_call e (k a b c : loc) :=
  Call (Val (su_next e)) [Val k; Val a; Val b; Val c].

Section Scan.
  Context `{!refinedcG Σ}.

  (* A step reads one type flag before taking either new reference.
     The key flag is a loan, so a later row may use the same class. *)
  Definition su_pair e row (R : iProp Σ) :=
    (su_key_flag (sr_key row) (sr_string row) ∗
      (su_key_flag (sr_key row) (sr_string row) -∗
        copy_refs (su_retain e) [sr_key row; sr_value row] R))%I.

  (* The dictionary cursor can skip holes. The dense tuple index is
     the number of copied pairs and is independent of this cursor. *)
  Fixpoint su_scan e k (rows : list su_row) (pos : Z) (R : iProp Σ) : iProp Σ :=
    (∀ a b c, number a pos -∗ b ↦|void*| -∗ c ↦|void*| -∗
      WP su_next_call e k a b c {{ v,
        match rows with
        | [] => ⌜val_to_Z v i32 = Some 0⌝ ∗ number a pos ∗ b ↦|void*| ∗ c ↦|void*| ∗ R
        | row :: rest => ∃ j, ⌜val_to_Z v i32 = Some 1 ∧ pos < j⌝ ∗
            number a j ∗ pointer_word b (sr_key row) ∗ pointer_word c (sr_value row) ∗
            su_pair e row (su_scan e k rest j R)
        end }})%I.
End Scan.
