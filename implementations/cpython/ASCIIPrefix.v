From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Representation.
From SnakeEyes.CPython Require Import ASCIIMask.

Local Open Scope Z_scope.

Fixpoint scan_prefix (bs : list byte) :=
  match bs with
  | [] => []
  | b :: tail => if decide (byte_val b < 128) then b :: scan_prefix tail else []
  end.

Definition scan_size (bs : list byte) := Z.of_nat (length bs).
Definition scanned bs := scan_size (scan_prefix bs).
Definition scan_output bs (old : val) :=
  (scan_bytes (scan_prefix bs) ++ drop (length (scan_prefix bs)) old)%list.

Lemma scan_prefix_app bs tail :
  Forall (λ b, byte_val b < 128) bs ->
  scan_prefix (bs ++ tail) = (bs ++ scan_prefix tail)%list.
Proof.
  induction 1; first done. cbn [app scan_prefix]. by rewrite decide_True // IHForall.
Qed.

Lemma scan_prefix_ascii bs :
  Forall (λ b, byte_val b < 128) bs -> scan_prefix bs = bs.
Proof.
  intros H. have Heq := scan_prefix_app bs [] H. by rewrite !app_nil_r in Heq.
Qed.

Lemma scan_prefix_bound bs : (length (scan_prefix bs) ≤ length bs)%nat.
Proof.
  induction bs as [|b tail IH]; first done. cbn [scan_prefix]. case_decide; simpl; lia.
Qed.

Lemma scan_prefix_split bs :
  ∃ tail, bs = (scan_prefix bs ++ tail)%list ∧
    Forall (λ b, byte_val b < 128) (scan_prefix bs) ∧
    match tail with [] => True | b :: _ => 128 ≤ byte_val b end.
Proof.
  induction bs as [|b bs [tail [Heq [Hall Hfirst]]]].
  - exists []. repeat split; constructor.
  - cbn [scan_prefix]. destruct (decide (byte_val b < 128)).
    + exists tail. split; first by simpl; f_equal. split; [by constructor|done].
    + exists (b :: bs). split; first done. split; [by constructor|lia].
Qed.

Lemma scan_size_app bs tail :
  scan_size (bs ++ tail) = scan_size bs + scan_size tail.
Proof. by rewrite /scan_size length_app Nat2Z.inj_add. Qed.

Lemma scanned_bound bs : 0 ≤ scanned bs ≤ scan_size bs.
Proof. rewrite /scanned /scan_size. pose proof (scan_prefix_bound bs). lia. Qed.

Lemma scanned_app bs tail :
  Forall (λ b, byte_val b < 128) bs ->
  scanned (bs ++ tail) = scan_size bs + scanned tail.
Proof. intros H. by rewrite /scanned scan_prefix_app // scan_size_app. Qed.

Lemma scan_output_app bs tail old rest :
  Forall (λ b, byte_val b < 128) bs -> length old = length bs ->
  scan_output (bs ++ tail) (old ++ rest) = (scan_bytes bs ++ scan_output tail rest)%list.
Proof.
  intros H Hlen. rewrite /scan_output scan_prefix_app // length_app -Hlen.
  rewrite drop_app_ge; last lia. rewrite Nat.add_comm Nat.add_sub.
  by rewrite /scan_bytes fmap_app assoc.
Qed.

Lemma scan_output_all bs old :
  Forall (λ b, byte_val b < 128) bs -> length old = length bs ->
  scan_output bs old = scan_bytes bs.
Proof.
  intros H Hlen. by rewrite /scan_output scan_prefix_ascii // -Hlen drop_all app_nil_r.
Qed.

Definition word_aligned (p : loc) := p.2 mod 8 = 0.

Lemma word_layout p :
  word_aligned p -> has_layout_loc p (it_layout u64).
Proof.
  intros H. rewrite /has_layout_loc /aligned_to. case_match; last done.
  change (8 | p.2). apply Z.mod_divide; done.
Qed.

Lemma aligned_step p :
  word_aligned p -> word_aligned (p +ₗ 8).
Proof.
  rewrite /word_aligned. change (p.2 mod 8 = 0 -> (p.2 + 8) mod 8 = 0).
  intros H. by rewrite Z.add_mod // H.
Qed.
