From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length.

Definition integer {m E} (out : api_result (length_value m) E) : api_result Z E :=
  match out with Returned n => Returned (length_Z n) | Raised e => Raised e end.

(* For AND use [second_on_true := true], for OR use false. The result
   is an argument identity. Only the first operand is tested. *)
Definition pick {A} (second_on_true : bool) (x y : A) b :=
  if Bool.eqb second_on_true b then y else x.

Definition chosen {O E} second_on_true (x y : O) (r : api_result bool E) : api_result O E :=
  match r with
  | Returned b => Returned (pick second_on_true x y b)
  | Raised e => Raised e
  end.

Lemma chosen_error {O E} second_on_true (x y : O) (r : api_result bool E) :
  pending (chosen second_on_true x y r) = pending r.
Proof. by destruct r. Qed.

Section Condition.
  Context {W O E : Type}.
  Variable test : O -> effect W bool E.

  Definition operand second_on_true x y : effect W O E :=
    chain (test x) (λ b, succeed (pick second_on_true x y b)).

  Lemma operand_exact second_on_true x y w out last :
    operand second_on_true x y w out last <->
    exists r, test x w r last /\ out = chosen second_on_true x y r.
  Proof.
    split.
    - intros (r & mid & Htest & Hrest). exists r.
      destruct r as [b|e]; destruct Hrest as [-> ->]; done.
    - intros (r & Htest & ->). exists r,last. split; last by destruct r. done.
  Qed.

  Lemma operand_at second_on_true x y w r last :
    effect_at (test x) w r last ->
    effect_at (operand second_on_true x y) w (chosen second_on_true x y r) last.
  Proof.
    intros Htest out after. rewrite operand_exact. split.
    - intros (t & Hstep & ->). by apply Htest in Hstep as [-> ->].
    - intros [-> ->]. exists r. split; last done. by apply Htest.
  Qed.

  Context {m : Z}.
  Variable size : O -> effect W (length_value m) E.

  Definition read_count x : effect W Z E := chain (size x) (λ n, succeed (length_Z n)).
  Definition guarded x : effect W Z E :=
    chain (test x) (λ b, if b then read_count x else succeed 0%Z).

  Lemma read_count_exact x w out after :
    read_count x w out after <-> exists r, size x w r after /\ out = integer r.
  Proof.
    split.
    - intros (r & mid & Hcount & Hrest). exists r.
      destruct r as [n|e]; destruct Hrest as [-> ->]; done.
    - intros (r & Hcount & ->). exists r,after. split; last by destruct r. done.
  Qed.

  Lemma guarded_exact x w out after :
    guarded x w out after <-> exists r mid, test x w r mid /\
      match r with
      | Returned true => exists n, size x mid n after /\ out = integer n
      | Returned false => out = Returned 0%Z /\ after = mid
      | Raised e => out = Raised e /\ after = mid
      end.
  Proof.
    split; intros (r & mid & Htest & Hrest); exists r,mid; split; first done.
    all: destruct r as [[|]|e]; try done.
    all: by apply read_count_exact.
  Qed.

  Lemma taken x w mid n last :
    effect_at (test x) w (Returned true) mid -> effect_at (size x) mid n last ->
    effect_at (guarded x) w (integer n) last.
  Proof.
    intros Htest Hsize out after.
    rewrite /guarded (chain_at _ _ true w mid Htest) read_count_exact. split.
    - intros (r & Hr & ->). by apply Hsize in Hr as [-> ->].
    - intros [-> ->]. exists n. split; last done. by apply Hsize.
  Qed.

  Lemma skipped x w mid :
    effect_at (test x) w (Returned false) mid ->
    effect_at (guarded x) w (Returned 0%Z) mid.
  Proof.
    intros Htest out after. by rewrite /guarded (chain_at _ _ false w mid Htest).
  Qed.

  Lemma failed x w e mid :
    effect_at (test x) w (Raised e) mid -> effect_at (guarded x) w (Raised e) mid.
  Proof. intros Htest. by apply (chain_error_at _ _ _ _ _ Htest). Qed.
End Condition.
