From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Result Text Codecs StringMutation.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition fill_prefix (old : cells) i ch :=
  replicate (Z.to_nat i) (Some ch) ++ skipn (Z.to_nat i) old.

Lemma fill_start old ch : fill_prefix old 0 ch = old.
Proof. done. Qed.

Lemma fill_length old i ch :
  0 ≤ i ≤ Z.of_nat (length old) -> length (fill_prefix old i ch) = length old.
Proof.
  intros Hi. rewrite /fill_prefix length_app length_replicate length_drop. lia.
Qed.

Lemma fill_advance old i ch :
  0 ≤ i -> replace_at (fill_prefix old i ch) i (Some ch) = fill_prefix old (i+1) ch.
Proof.
  intros Hi. rewrite /replace_at /fill_prefix.
  rewrite take_app_le; last by rewrite length_replicate.
  rewrite take_ge; last by rewrite length_replicate.
  rewrite drop_app_ge; last by rewrite length_replicate; lia.
  rewrite length_replicate drop_drop.
  replace (Z.to_nat i + (S (Z.to_nat i) - Z.to_nat i))%nat with (S (Z.to_nat i)) by lia.
  replace (Z.to_nat (i+1)) with (S (Z.to_nat i)) by lia.
  by rewrite (replicate_S_end (Z.to_nat i)) -app_assoc.
Qed.

Lemma fill_done old ch :
  fill_prefix old (Z.of_nat (length old)) ch = map Some (replicate (length old) ch).
Proof.
  rewrite /fill_prefix Nat2Z.id drop_ge; last done.
  by rewrite app_nil_r -(fmap_replicate Some).
Qed.

Lemma fill_lookup count i ch :
  0 ≤ i < Z.of_nat count -> at_index (replicate count ch) i = Some (ch : Z).
Proof.
  intros Hi. rewrite /at_index (proj2 (Z.ltb_ge i 0) ltac:(lia)).
  have -> : replicate count ch = repeat ch count.
  { clear Hi. induction count; first done. by rewrite replicate_S IHcount. }
  apply nth_error_repeat. lia.
Qed.

Section Trace.
  Context {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable x : O.
  Variable old : cells.
  Variable ch : Z.
  Variable start : W.

  (* Record each committed step, so errors expose the prefix that was
     written instead of discarding the intermediate world transitions. *)
  Inductive filled : Z -> W -> Prop :=
  | FillZero : filled 0 start
  | FillNext i w after :
      filled i w -> 0 ≤ i < Z.of_nat (length old) ->
      write model x (fill_prefix old i ch) i ch w
        (fill_prefix old (i+1) ch) (Returned tt) after ->
      filled (i+1) after.
End Trace.
