From Stdlib Require Import ZArith List Lia ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Integral LongLiteral LongConversion LongInput.
Import ListNotations.
Local Open Scope Z_scope.

Section Answers.
  Context {W O E : Type}.
  Variable m : input_model W O E.
  Local Notation q := (parser m).
  Local Notation ints := (integers q).
  Local Notation drop := (release q).
  Implicit Types (s : subject O) (x y : O) (data : text) (w mid after : W).

  Definition stable s :=
    forall y w mid n, release_ascii m s None w mid ->
      integer_payload ints w y = Some n ->
      integer_payload ints mid y = Some n /\
      (exact_integer ints w y -> exact_integer ints mid y).

  Lemma bytes_stable x : stable (ByteString x).
  Proof. by intros y w mid n ->. Qed.

  Lemma builtin_exact data lit w x after written :
    parse 10 data = Parsed lit -> uses_helper (has_helper q) lit = false ->
    from_string q data 10 w (Returned x) after written -> exact_integer ints after x.
  Proof.
    intros Hparse Hnative. rewrite /from_string Hparse.
    destruct (limited q w lit); first by intros [_ [e [Hbad _]]].
    intros ([n|e] & ready & _ & H); last by destruct H as [_ [Hbad _]].
    destruct H as [_ [_ H]]. destruct (rejects lit n); first by destruct H as [e [Hbad _]].
    destruct H as [_ (z & _ & _ & Hexact)]. by apply Hexact.
  Qed.

  (* Exactness and arithmetic are independent observations. A helper
     may return a subclass with the right value or an exact int with
     an unrelated value. *)
  Definition checked_answer data w y after :=
    ~In 0 data /\ exists lit z,
      parse 10 data = Parsed lit /\ limited q w lit = false /\
      integer_payload ints after y = Some z /\
      (faithful q w lit -> evaluate 10 data = Some z) /\
      (uses_helper (has_helper q) lit = false -> exact_integer ints after y).

  Theorem checked_integer s data w y after :
    stable s -> whole m s data w (Returned y) after -> checked_answer data w y after.
  Proof.
    intros Hstable Hwhole. apply whole_returned in Hwhole as [Hnone (mid & Hp & Hd)].
    destruct (parsed_integer _ _ _ _ _ _ _ Hp) as [_ (lit & z & Hparse & Hl & Hz & Hvalue)].
    destruct (Hstable y mid after z Hd Hz) as [Hz' Hkeep].
    split; first done. exists lit,z. repeat split; try done.
    intros Hnative. apply Hkeep. exact (builtin_exact data lit w y mid _ Hparse Hnative Hp).
  Qed.

  Lemma short_answer data w y after lit :
    parse 10 data = Parsed lit -> count lit <= 6000 -> checked_answer data w y after ->
    exact_integer ints after y /\
    exists n, integer_payload ints after y = Some n /\ evaluate 10 data = Some n.
  Proof.
    intros Hparse Hlimit [_ (seen & z & Hseen & _ & Hz & Hvalue & Hexact)].
    rewrite Hparse in Hseen. injection Hseen as <-.
    have Hnative : uses_helper (has_helper q) lit = false.
    { unfold uses_helper. by rewrite (proj2 (Z.ltb_ge _ _) Hlimit) Bool.andb_false_r. }
    split; first by apply Hexact. exists z. split; first done. apply Hvalue. by left.
  Qed.

  Corollary bytes_answer x data w y after :
    whole m (ByteString x) data w (Returned y) after -> checked_answer data w y after.
  Proof. apply checked_integer, bytes_stable. Qed.

  (* A syntax failure writes a position. Both wrappers replace that
     diagnostic. The original remains pending through the separate
     ASCII release, where applicable. *)
  Lemma syntax_failure s data w pos out after :
    parse 10 (prefix data) = BadLiteral pos ->
    whole m s data w out after <->
    exists old mid ready e, fail q (LiteralError (prefix data) 10) w old mid /\
      release_ascii m s (Some old) mid ready /\
      diagnose m (describe s data) (Some old) ready e after /\ out = Raised e.
  Proof.
    intros Hbad. split.
    - intros (first & written & mid & ready & Hp & Hd & Hcheck).
      rewrite /from_string Hbad in Hp. destruct Hp as [-> (old & -> & Herr)].
      destruct Hcheck as (e & -> & Hreport). by exists old,mid,ready,e.
    - intros (old & mid & ready & e & Herr & Hd & Hreport & ->).
      exists (Raised old), (Some pos), mid, ready. split.
      + rewrite /from_string Hbad. split; first done. by exists old.
      + split; first done. by exists e.
  Qed.

  Lemma limit_failure s data w lit out after :
    parse 10 (prefix data) = Parsed lit -> limited q w lit = true ->
    whole m s data w out after <->
    exists e mid, out = Raised e /\
      fail q (DigitLimit (maximum_digits q w) (count lit)) w e mid /\
      release_ascii m s (Some e) mid after.
  Proof.
    intros Hparse Hlimit. split.
    - intros (first & written & mid & ready & Hp & Hd & Hcheck).
      rewrite /from_string Hparse Hlimit in Hp. destruct Hp as [-> (e & -> & Herr)].
      destruct Hcheck as [-> ->]. by exists e,mid.
    - intros (e & mid & -> & Herr & Hd).
      exists (Raised e),None,mid,after. split; last done.
      rewrite /from_string Hparse Hlimit. split; first done. by exists e.
  Qed.

  Lemma worker_failure s data w lit out after :
    parse 10 (prefix data) = Parsed lit -> limited q w lit = false ->
    (forall n ready, ~compute_digits q lit w (Returned n) ready) ->
    whole m s data w out after <->
    exists e mid, out = Raised e /\ compute_digits q lit w (Raised e) mid /\
      release_ascii m s (Some e) mid after.
  Proof.
    intros Hparse Hlimit Hnever. split.
    - intros (first & written & mid & ready & Hp & Hd & Hcheck).
      rewrite /from_string Hparse Hlimit in Hp.
      destruct Hp as ([n|e] & built & Hbuild & H); first by exfalso; eapply Hnever; eassumption.
      destruct H as [-> [-> ->]]. destruct Hcheck as [-> ->]. by exists e,built.
    - intros (e & mid & -> & Herr & Hd).
      exists (Raised e),None,mid,after. split; last done.
      rewrite /from_string Hparse Hlimit. by exists (Raised e),mid.
  Qed.

  Lemma partial_success s data w tmp mid out after :
    In 0 data ->
    (forall r pos ready, from_string q (prefix data) 10 w r ready pos <->
       r = Returned tmp /\ pos = Some (length (prefix data)) /\ ready = mid) ->
    whole m s data w out after <->
    exists ready last e, release_ascii m s None mid ready /\
      drop tmp None ready last /\ diagnose m (describe s data) None last e after /\
      out = Raised e.
  Proof.
    intros Hnul Hparse.
    have Hshort : length (prefix data) <> length data.
    { intros H. exact (proj2 (proj2 (prefix_length data) H) Hnul). }
    split.
    - intros (first & written & done_parse & ready & Hp & Hd & Hcheck).
      apply Hparse in Hp as [-> [-> ->]].
      rewrite /check /accept (proj2 (Nat.eqb_neq _ _) Hshort) in Hcheck.
      destruct Hcheck as (last & Hdrop & e & -> & Hreport). by exists ready,last,e.
    - intros (ready & last & e & Hd & Hdrop & Hreport & ->).
      exists (Returned tmp), (Some (length (prefix data))), mid, ready. split; first by apply Hparse.
      split; first done. rewrite /check /accept (proj2 (Nat.eqb_neq _ _) Hshort).
      exists last. split; first done. by exists e.
  Qed.
End Answers.
