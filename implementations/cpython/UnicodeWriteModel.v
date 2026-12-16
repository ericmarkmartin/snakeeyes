From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed StringMutation.
From SnakeEyes.CPython Require Import IndexBounds UnicodeClass UnicodeMaximum UnicodeModifiable
  UnicodeWriteGuard UnicodeWriteSlot UnicodeWriteLimit UnicodeWrite.

Local Open Scope Z_scope.

Section Model.
  Context {W O E : Type}.
  Variable model : mutation_model W O E.

  (* For a noncompact object the C body stops before inspecting the
     modification policy. For compact objects it must agree with the
     physical count, hash, intern flags and exact type check. *)
  Definition write_shape w x m s flags c :=
    limit model w x = (if write_rejected flags (wi_byte s) then None else Some (class_limit c)) ∧
    (write_rejected flags (wi_byte s) = false ->
      writable model w x = modifiable m s ∧ write_class (wi_byte s) c).

  Lemma write_problem_exact w x m s flags c old i ch :
    write_shape w x m s flags c ->
    write_problem m s flags (Z.of_nat (length old)) c i ch = write_error model w x old i ch.
  Proof.
    intros [Hlimit Hshape]. rewrite /write_problem /write_error Hlimit.
    destruct (write_rejected flags (wi_byte s)); first done.
    rewrite (proj1 (Hshape eq_refl)). destruct (at_index old i) eqn:Hi.
    - destruct (in_range i (Z.of_nat (length old))) eqn:Hin; last first.
      { apply at_index_none in Hin. congruence. }
      rewrite /modify_error /width_error. destruct (modifiable m s); last done.
      destruct (class_limit c <? ch) eqn:Hch; [apply Z.ltb_lt in Hch|apply Z.ltb_ge in Hch];
        case_decide; done || lia.
    - by rewrite (proj1 (at_index_none _ _) Hi).
  Qed.

  Lemma write_ok_index w x old i ch :
    write_error model w x old i ch = None -> in_range i (Z.of_nat (length old)) = true.
  Proof.
    rewrite /write_error. destruct (limit model w x); last done.
    destruct (in_range i (Z.of_nat (length old))) eqn:Hin; first done.
    by rewrite (proj2 (at_index_none _ _) Hin).
  Qed.
End Model.
