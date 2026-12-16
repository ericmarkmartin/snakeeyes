From Stdlib Require Import String ZArith List Bool Lia ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Metadata DoubleText
  Floating DoubleConversion LongInput FloatWords FloatSyntax.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Token.
  Context {W O E D : Type}.
  Variable m : conversion W O E D.

  (* Only the decimal branch uses the rounding oracle. Infinity and
     NaN preserve the sign from the spelling. All three cases accept
     the very same tokens as the stand-alone PyOS parser. *)
  Definition value kind data :=
    match kind with
    | Invalid => None
    | Decimal => Some (rounded m data)
    | Inf n => Some (infinity m n)
    | NaN n => Some (nan m n)
    end.

  Definition recognized data d :=
    let input := left_trim data in
    let scan := scan_input input in
    ~In 0 data /\ input <> [] /\ consumed scan = length (core data) /\
      value (form scan) (core data) = Some d.

  Definition spelling data d :=
    placed false data = true /\ recognized (strip data) d.

  Lemma backend_success s w d pos after :
    parse m true None s w (Returned d) pos after <->
    pos = consumed (scan_input s) /\
      value (form (scan_input s)) (firstn pos s) = Some d /\ after = w.
  Proof.
    rewrite /parse /convert /=. destruct (scan_input s) as [[| |neg|neg] n];
      cbn [form consumed value succeed reject].
    - split; [intros [[_ [_ [e [H _]]]]|[_ [e [H _]]]]|intros [_ [H _]]]; discriminate.
    - destruct (classify m (rounded m (firstn n s))).
      all: split.
      all: try (intros [[_ [_ [e [H _]]]]|[-> [[= ->] ->]]]; [discriminate|done]).
      all: intros [-> [[= <-] ->]]; by right.
    - split.
      + intros [[H _]|[-> [[= ->] ->]]]; [discriminate|done].
      + intros [-> [[= <-] ->]]. by right.
    - split.
      + intros [[H _]|[-> [[= ->] ->]]]; [discriminate|done].
      + intros [-> [[= <-] ->]]. by right.
  Qed.

  Lemma backend_failure s w e pos after :
    parse m true None s w (Raised e) pos after ->
    pos = 0%nat /\ ((form (scan_input s) = Decimal /\ report m ParseAllocation w e after) \/
      (form (scan_input s) = Invalid /\ report m (BadNumber s) w e after)).
  Proof.
    intros [[Hd [-> [err [[= <-] H]]]]|[-> H]]; first by auto.
    rewrite /convert /= in H.
    destruct (form (scan_input s)) eqn:Hkind.
    - destruct H as (err & [= <-] & Hr). split; [by apply invalid_start|auto].
    - destruct (classify m (rounded m (firstn (consumed (scan_input s)) s)));
        by destruct H as [H _].
    - by destruct H as [H _].
    - by destruct H as [H _].
  Qed.

  Lemma token_end data w d after :
    left_trim data <> [] ->
    (parse m true None (prefix (left_trim data)) w (Returned d) (length (core data)) after <->
      recognized data d /\ after = w).
  Proof.
    intros Hne. rewrite backend_success /recognized.
    have Hcore : firstn (length (core data)) (left_trim data) = core data.
    { destruct (right_split (left_trim data)) as (tail & He & _).
      change (left_trim data = core data ++ tail) in He.
      by rewrite He firstn_app firstn_all Nat.sub_diag app_nil_r. }
    split.
    - intros [Hend [Hv ->]]. destruct (full_prefix data ltac:(rewrite Hend; apply consumed_bound))
        as [Hz Hp]. rewrite Hp Hcore in Hv. rewrite Hp in Hend.
      split; last done. repeat split; congruence.
    - intros [[Hz [_ [Hend Hv]]] ->].
      have Hp : prefix (left_trim data) = left_trim data.
      { apply RadixRoundTrip.prefix_full. by rewrite (proj1 (trim_excludes _ 0 eq_refl)). }
      by rewrite Hp Hcore Hend.
  Qed.

  Lemma recognized_zero data d : spelling data d -> ~In 0 data.
  Proof.
    intros [_ [Hz _]]. rewrite (strip_keep data 0 ltac:(done)) in Hz. done.
  Qed.

  Theorem spelling_complete ascii s d :
    spelling (DecimalChars.digits ascii s) d ->
    ~In 0 s /\ length (DecimalChars.digits ascii s) = length s.
  Proof.
    intros H. apply (normalized_float ascii s); first exact (recognized_zero _ _ H).
    by destruct H as [_ [_ [_ [Hend _]]]].
  Qed.

  Example sentinel : spelling (ascii " -1 ") (minus_one (floats m)).
  Proof.
    split; first done. split; first (simpl; intuition discriminate).
    split; first done. split; first done.
    change (Some (rounded m (ascii "-1")) = Some (minus_one (floats m))). by rewrite rounded_sentinel.
  Qed.

  Example exponent_word :
    spelling (ascii " +1_0.5_0e-1_2 ") (rounded m (ascii "+10.50e-12")).
  Proof. split; first done. split; first (simpl; intuition discriminate). by repeat split. Qed.

  Example negative_nan : spelling (ascii "-nAn") (nan m true).
  Proof. split; first done. split; first (simpl; intuition discriminate). by repeat split. Qed.

  Example infinity_word : spelling (ascii "+InFiNiTy") (infinity m false).
  Proof. split; first done. split; first (simpl; intuition discriminate). by repeat split. Qed.
End Token.
