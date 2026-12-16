From Stdlib Require Import List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Codecs Integral LongLiteral LongConversion
  LongInput LongCheck DecimalSyntax LongText BufferAccess BufferScope BufferSnapshot.
Local Open Scope Z_scope.

Record buffer_input (W O B K T E : Type) := BufferInput {
  decimal_parser : input_model W O E;
  access : access_model W O B K T E;
  codecs : codec_model W O E;
  image : W -> issued T O B -> option text;
  type_error : O -> E -> W -> E -> W -> Prop
}.
Arguments BufferInput {W O B K T E} _ _ _ _ _.
Arguments decimal_parser {W O B K T E} _.
Arguments access {W O B K T E} _.
Arguments codecs {W O B K T E} _.
Arguments image {W O B K T E} _.
Arguments type_error {W O B K T E} _.

Section Export.
  Context {W O B K T E : Type}.
  Variable m : buffer_input W O B K T E.
  Local Notation q := (decimal_parser m).
  Local Notation cm := (codecs m).
  Local Notation copy := (input_call cm (CopyBytes Bytes)).
  Local Notation get := (acquire (access m)).
  Local Notation close := (BufferAccess.release (access m)).
  Local Notation drop := (LongConversion.release (parser q)).
  Local Notation snapshot_of := (snapshot cm (image m)).
  Local Notation report := (type_error m).
  Implicit Types (x tmp y : O) (w ready copied mid end_copy after : W).

  Definition parse_copy tmp := whole q (ByteString tmp).
  Definition parse_view := through_snapshot cm (image m) drop parse_copy.
  Definition from_export := with_simple (access m) report parse_view.
  Definition from_buffers select make := TextInput q select make from_export.

  Lemma export_success x w y after :
    from_export x w (Returned y) after <->
    exists i ready data tmp copied mid end_copy,
      get x 0 w (Returned i) ready /\ sampled (image m) i ready data /\
      copy data ready (Returned tmp) copied /\ parse_copy tmp data copied (Returned y) mid /\
      drop tmp None mid end_copy /\ close i None end_copy after.
  Proof.
    unfold from_export. rewrite simple_returned. split.
    - intros (i & ready & last & Hg & Hparse & Hclose).
      apply snapshot_returned in Hparse as (tmp & data & copied & mid & Hs & Hcopy & H & Hd).
      by exists i,ready,data,tmp,copied,mid,last.
    - intros (i & ready & data & tmp & copied & mid & last & Hg & Hs & Hcopy & H & Hd & Hclose).
      exists i, ready, last. split; first done. split; last done.
      apply snapshot_returned. by exists tmp,data,copied,mid.
  Qed.

  (* No validity claim is made about the source image at the end.
     In particular the decimal helper can change it before release. *)
  Lemma export_answer x w y after :
    from_export x w (Returned y) after ->
    exists i ready data tmp copied mid end_copy,
      get x 0 w (Returned i) ready /\ sampled (image m) i ready data /\
      Codecs.buffer cm Bytes copied tmp = Some data /\
      checked_answer q data copied y mid /\
      drop tmp None mid end_copy /\ close i None end_copy after.
  Proof.
    intros H. apply export_success in H
      as (i & ready & data & tmp & copied & mid & last & Hg & Hs & [_ Hb] & H & Hd & Hclose).
    exists i,ready,data,tmp,copied,mid,last. split; first done. split; first done.
    split; first done. split; last done. exact (bytes_answer q tmp data copied y mid H).
  Qed.

  Lemma exported_zero x w i ready data out after :
    effect_at (get x 0) w (Returned i) ready ->
    image m ready i = Some data -> In 0 data ->
    from_export x w out after -> exists e, out = Raised e.
  Proof.
    intros Hget Hdata Hz H. destruct out as [y|e]; last by exists e.
    apply export_answer in H
      as (j & first & s & tmp & made & u & last & Hg & [Hs _] & _ & [Hnone _] & _).
    apply Hget in Hg as [[= ->] ->]. rewrite Hdata in Hs. by injection Hs as <-.
  Qed.

  Lemma export_refused x w old ready :
    effect_at (get x 0) w (Raised old) ready ->
    forall out after, from_export x w out after <-> reject (report x old) ready out after.
  Proof. apply on_refusal. Qed.

  Lemma export_copy_error x w i ready data e mid after :
    effect_at (get x 0) w (Returned i) ready ->
    sampled (image m) i ready data -> effect_at (copy data) ready (Raised e) mid ->
    (forall last, close i (Some e) mid last <-> last = after) ->
    effect_at (from_export x) w (Raised e) after.
  Proof.
    intros Hg Hdata Hcopy Hd. eapply simple_at; [exact Hg| |exact Hd].
    apply copy_failure. exact (sampled_at cm (image m) i ready data (Raised e) mid Hdata Hcopy).
  Qed.

  (* Once a copy has been made, disposal of the bytes precedes
     the release callback on both normal and exceptional paths. *)
  Lemma on_copy x w i ready tmp data copied :
    effect_at (get x 0) w (Returned i) ready -> sampled (image m) i ready data ->
    effect_at (copy data) ready (Returned tmp) copied ->
    forall out after, from_export x w out after <->
      exists mid end_copy, parse_copy tmp data copied out mid /\
        drop tmp (pending out) mid end_copy /\ close i (pending out) end_copy after.
  Proof.
    intros Hg Hdata Hcopy out after. unfold from_export.
    rewrite (after_acquisition _ _ _ _ _ _ _ Hg).
    have Hsnap := sampled_at cm (image m) i ready data (Returned tmp) copied Hdata Hcopy.
    split.
    - intros (last & Hparse & Hclose).
      apply (chain_at _ _ _ _ _ Hsnap) in Hparse as (mid & H & Hd).
      by exists mid,last.
    - intros (mid & last & H & Hd & Hclose).
      exists last. split; last done. unfold parse_view, through_snapshot.
      rewrite (chain_at _ _ _ _ _ Hsnap). by exists mid.
  Qed.

  Lemma export_at x w i ready tmp data copied out mid end_copy after :
    effect_at (get x 0) w (Returned i) ready -> sampled (image m) i ready data ->
    effect_at (copy data) ready (Returned tmp) copied ->
    effect_at (parse_copy tmp data) copied out mid ->
    (forall last, drop tmp (pending out) mid last <-> last = end_copy) ->
    (forall last, close i (pending out) end_copy last <-> last = after) ->
    effect_at (from_export x) w out after.
  Proof.
    intros Hg Hdata Hcopy Hparse Hd Hclose.
    eapply simple_at; [exact Hg| |exact Hclose].
    eapply snapshot_at; [|exact Hparse|exact Hd].
    exact (sampled_at cm (image m) i ready data (Returned tmp) copied Hdata Hcopy).
  Qed.

  Lemma partial_copy x w i ready tmp data copied value parsed :
    effect_at (get x 0) w (Returned i) ready -> sampled (image m) i ready data ->
    effect_at (copy data) ready (Returned tmp) copied -> In 0 data ->
    (forall r pos last, from_string (parser q) (LongInput.prefix data) 10 copied r last pos <->
      r = Returned value /\ pos = Some (length (LongInput.prefix data)) /\ last = parsed) ->
    forall out after, from_export x w out after <->
      exists last e diagnosed end_copy,
        drop value None parsed last /\
        diagnose q (InvalidBytes (firstn 200 data)) None last e diagnosed /\
        drop tmp (Some e) diagnosed end_copy /\ close i (Some e) end_copy after /\
        out = Raised e.
  Proof.
    intros Hg Hdata Hcopy Hz Hparse out after.
    rewrite (on_copy _ _ _ _ _ _ _ Hg Hdata Hcopy). split.
    - intros (mid & last & H & Hd & Hclose).
      apply (partial_success q (ByteString tmp) data copied value parsed out mid Hz Hparse)
        in H as (start & printed & e & -> & Hvalue & Hbad & ->).
      by exists printed,e,mid,last.
    - intros (printed & e & mid & last & Hvalue & Hbad & Hd & Hclose & ->).
      exists mid,last. split; last done.
      apply (partial_success q (ByteString tmp) data copied value parsed (Raised e) mid Hz Hparse).
      by exists parsed,printed,e.
  Qed.

  Local Notation ints := (integers (parser q)).
  Definition preserves_result i :=
    forall tmp y n mid end_copy after,
      drop tmp None mid end_copy -> close i None end_copy after ->
      exact_integer ints mid y -> integer_payload ints mid y = Some n ->
      exact_integer ints after y /\ integer_payload ints after y = Some n.

  (* The release callback may change the source image. Only the
     integer object held by the caller must remain stable. *)
  Lemma export_value x w i ready data y after n :
    effect_at (get x 0) w (Returned i) ready -> image m ready i = Some data ->
    character_count data <= 6000 -> evaluate 10 data = Some n ->
    preserves_result i -> from_export x w (Returned y) after ->
    exact_integer ints after y /\ integer_payload ints after y = Some n.
  Proof.
    intros Hget Himage Hlen Hval Hstable Hrun.
    apply export_answer in Hrun as
      (j & first & raw & tmp & copied & mid & last & Hg & [Hraw _] & _ & Hanswer & Hd & Hclose).
    apply Hget in Hg as [[= ->] ->]. rewrite Himage in Hraw. injection Hraw as <-.
    pose proof Hanswer as [_ (lit & z & Hparse & _)].
    destruct (decimal_syntax _ _ Hparse) as [_ Hcount].
    destruct (short_answer q data copied y mid lit Hparse (Z.le_trans _ _ _ Hcount Hlen)
      Hanswer) as [Hex (value & Hy & Heval)].
    rewrite Hval in Heval. injection Heval as ->.
    exact (Hstable tmp y value mid last after Hd Hclose Hex Hy).
  Qed.
End Export.
