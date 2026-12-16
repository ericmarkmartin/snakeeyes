From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.

Local Open Scope Z_scope.

(* The translated CPython operations use ordinary signed-to-unsigned
   casts. Their Caesium rule requires a nonnegative input. The separate
   checked specialization reads the corresponding unsigned word. *)
Inductive wide_read := WideCast | WideWord.

Definition readable (r : wide_read) c :=
  (c ∈ i32 ∧ match r with WideCast => 0 ≤ c | WideWord => True end).

Definition as_word c := if decide (c < 0) then c + 2^32 else c.

Lemma as_word_range c : c ∈ i32 -> as_word c ∈ u32.
Proof.
  change (-2^31 ≤ c ≤ 2^31-1 -> 0 ≤ as_word c ≤ 2^32-1).
  rewrite /as_word. case_decide; lia.
Qed.

Lemma as_word_bytes c : c ∈ i32 -> i2v c i32 = i2v (as_word c) u32.
Proof.
  intros Hc. have Hr := as_word_range _ Hc.
  rewrite /i2v /val_of_Z (bool_decide_true _ Hc) (bool_decide_true _ Hr).
  rewrite (bool_decide_false (as_word c < 0)); last by destruct Hr; change (0 ≤ as_word c) in H; lia.
  rewrite /as_word. case_decide.
  - rewrite bool_decide_true; done.
  - rewrite bool_decide_false; done.
Qed.

Lemma as_word_valid c :
  c ∈ i32 -> (as_word c ≤ 1114111 <-> codepoint c).
Proof.
  intros Hc. change (-2^31 ≤ c ≤ 2^31-1) in Hc. rewrite /as_word /codepoint. case_decide; lia.
Qed.

Lemma as_word_identity c : codepoint c -> as_word c = c.
Proof. rewrite /codepoint /as_word. intros Hc. rewrite decide_False; lia. Qed.

Lemma as_word_codepoint c : is_codepoint c = true <-> codepoint c.
Proof. by rewrite /is_codepoint andb_true_iff Z.leb_le Z.leb_le. Qed.

Fixpoint wide_first_bad (s : text) : option Z :=
  match s with
  | [] => None
  | c :: rest => if is_codepoint c then wide_first_bad rest else Some c
  end.

Lemma wide_no_bad s : wide_first_bad s = None <-> valid_text s.
Proof.
  rewrite -all_codepoints. induction s as [|c s IH]; first done.
  cbn [wide_first_bad forallb]. by destruct (is_codepoint c).
Qed.

Lemma wide_bad_member s c :
  wide_first_bad s = Some c -> List.In c s ∧ ¬codepoint c.
Proof.
  induction s as [|x s IH]; first discriminate.
  cbn [wide_first_bad]. destruct (is_codepoint x) eqn:Hx.
  - intros Hbad. destruct (IH Hbad) as [Hin Hbadc]. split; first by right. done.
  - intros Heq. injection Heq as <-. split; first by left. by rewrite -as_word_codepoint Hx.
Qed.

Fixpoint wide_peak (s : text) : Z :=
  match s with [] => 0 | c :: rest => Z.max c (wide_peak rest) end.

Lemma wide_peak_bound s :
  valid_text s -> codepoint (wide_peak s) ∧ Forall (λ c, c ≤ wide_peak s) s.
Proof.
  intros Hvalid. induction Hvalid as [|c s Hc Hs [Hpeak IH]].
  - split; [by split|done].
  - cbn [wide_peak]. split.
    + unfold codepoint in *. lia.
    + constructor; first lia. apply Forall_forall. intros x Hx.
      apply Forall_forall with (x := x) in IH; [lia|done].
Qed.

(* A failure leaves the offending unsigned value in maxchar. *)
Definition wide_last m s :=
  match wide_first_bad s with
  | Some c => as_word c
  | None => Z.max m (wide_peak s)
  end.

Lemma wide_last_more c s m :
  is_codepoint c = true -> wide_last m (c :: s) = wide_last (Z.max m c) s.
Proof.
  intros Hc. rewrite /wide_last /= Hc. destruct (wide_first_bad s); [done|lia].
Qed.

Lemma wide_last_empty m : 0 ≤ m -> wide_last m [] = m.
Proof. rewrite /wide_last /=. lia. Qed.
