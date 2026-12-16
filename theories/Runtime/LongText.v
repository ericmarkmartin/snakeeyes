From Stdlib Require Import ZArith List ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Integral LongConversion LongLiteral
  LongInput LongCheck DecimalChars DecimalSyntax.
Local Open Scope Z_scope.

From SnakeEyes.Runtime Require Export DecimalSurface.

Record text_input (W O E : Type) := TextInput {
  reader : input_model W O E;
  view : W -> O -> surface;
  make_ascii : O -> text -> effect W O E;
  exported : O -> effect W O E
}.
Arguments TextInput {W O E} _ _ _ _.
Arguments reader {W O E} _.
Arguments view {W O E} _.
Arguments make_ascii {W O E} _.
Arguments exported {W O E} _.

Section Read.
  Context {W O E : Type}.
  Variable m : text_input W O E.
  Local Notation q := (reader m).
  Local Notation ints := (integers (parser q)).
  Local Notation read := (whole q).
  Implicit Types (x y : O) (w ready after : W) (data : text).

  (* For an ASCII source, acquire another reference to x. Otherwise
     allocation may fail before parsing. *)
  Definition prepare x (ascii : bool) data :=
    prepare_ascii (make_ascii m) x ascii data.
  Definition parse_surface x k : effect W O E :=
    match k with
    | Binary data => read (ByteString x) data
    | Characters ascii data => chain (prepare x ascii data)
        (fun tmp => read (Transformed x tmp) (digits ascii data))
    | Exporter => exported m x
    end.
  Definition read_decimal x : effect W O E := fun w => parse_surface x (view m w x) w.

  Definition prepared x w s ready :=
    match view m w x, s with
    | Binary _, ByteString owner => owner = x /\ ready = w
    | Characters ascii data, Transformed owner tmp =>
        owner = x /\ prepare x ascii data w (Returned tmp) ready
    | _,_ => False
    end.

  Theorem sized_success x w ascii data y after :
    shape (view m w x) = Some (ascii,data) ->
    read_decimal x w (Returned y) after <->
    exists s ready, prepared x w s ready /\ read s (digits ascii data) ready (Returned y) after.
  Proof.
    rewrite /read_decimal /prepared. destruct (view m w x) as [a raw|raw|]; last done.
    - intros [= -> ->]. split.
      + intros ([tmp|e] & ready & Hp & H); last by destruct H as [Hbad _].
        exists (Transformed x tmp), ready. done.
      + intros ([owner|owner tmp] & ready & Hp & H); first done.
        destruct Hp as [-> Hp]. by exists (Returned tmp),ready.
    - intros [= <- ->]. split.
      + intros H. by exists (ByteString x),w.
      + intros ([owner|owner tmp] & ready & Hp & H); last done.
        by destruct Hp as [-> ->].
  Qed.

  (* A malformed character may truncate the transformed spelling. A
     successful parse excludes that case and hence has full length
     even relative to the original Unicode object. *)
  Lemma complete x w ascii data y after :
    shape (view m w x) = Some (ascii,data) -> read_decimal x w (Returned y) after ->
    ~In 0 data /\ length (digits ascii data) = length data /\
    exists lit, parse 10 (digits ascii data) = Parsed lit /\ count lit <= Z.of_nat (length data).
  Proof.
    intros Hk H. apply (sized_success _ _ _ _ _ _ Hk) in H as (s & ready & Hp & H).
    apply whole_returned in H as [Hz (mid & Hparse & Hd)].
    destruct (parsed_integer _ _ _ _ _ _ _ Hparse) as [_ (lit & _ & Hlit & _)].
    destruct (normalized_decimal _ _ _ Hlit Hz) as [Hnone [Hlen Hcount]].
    split; first done. split; first done. by exists lit.
  Qed.

  Corollary embedded_zero x w ascii data out after :
    shape (view m w x) = Some (ascii,data) -> In 0 data ->
    read_decimal x w out after -> exists e, out = Raised e.
  Proof.
    intros Hk Hz H. destruct out as [y|e]; last by exists e.
    destruct (complete _ _ _ _ _ _ Hk H) as [Hnone _]. contradiction.
  Qed.

  Definition preserves x w := forall s ready, prepared x w s ready -> stable q s.

  Lemma binary_preserves x data w : view m w x = Binary data -> preserves x w.
  Proof.
    intros Hk [owner|owner tmp] ready; rewrite /prepared Hk; last done.
    intros _. apply bytes_stable.
  Qed.

  Definition decoded ascii data y after :=
    exact_integer ints after y /\ exists n, integer_payload ints after y = Some n /\
      evaluate 10 (digits ascii data) = Some n.

  Theorem short_decimal x w ascii data y after :
    shape (view m w x) = Some (ascii,data) -> Z.of_nat (length data) <= 6000 ->
    preserves x w -> read_decimal x w (Returned y) after -> decoded ascii data y after.
  Proof.
    intros Hk Hshort Hstable H.
    destruct (complete _ _ _ _ _ _ Hk H) as [_ [_ (lit & Hlit & Hcount)]].
    apply (sized_success _ _ _ _ _ _ Hk) in H as (s & ready & Hp & H).
    exact (short_answer q _ _ _ _ _ Hlit (Z.le_trans _ _ _ Hcount Hshort)
      (checked_integer q _ _ _ _ _ (Hstable _ _ Hp) H)).
  Qed.

  Corollary decimal_bytes x data w y after :
    view m w x = Binary data -> Z.of_nat (length data) <= 6000 ->
    read_decimal x w (Returned y) after -> decoded true data y after.
  Proof.
    intros Hk Hshort. apply (short_decimal x w true data); try done.
    - by rewrite Hk.
    - exact (binary_preserves x data w Hk).
  Qed.

  Lemma ascii_source x data w out after :
    view m w x = Characters true data ->
    read_decimal x w out after <-> read (Transformed x x) data w out after.
  Proof.
    intros Hk. rewrite /read_decimal Hk. split.
    - intros ([tmp|e] & ready & Hp & H); last by destruct Hp as [Hbad _].
      by destruct Hp as [[= ->] ->].
    - intros H. by exists (Returned x),w.
  Qed.
End Read.
