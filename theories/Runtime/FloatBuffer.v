From Stdlib Require Import List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs DecimalSurface
  Floating DoubleConversion FloatInput FloatToken FloatText BufferAccess
  BufferSnapshot BufferKeep.
Local Open Scope Z_scope.

Record export_input (W O E D R B K T : Type) := ExportInput {
  parser : scalar_input W O E D R;
  access : access_model W O B K T E;
  codecs : codec_model W O E;
  image : W -> issued T O B -> option text;
  refuse : O -> E -> W -> E -> W -> Prop;
  release : O -> option E -> W -> W -> Prop
}.
Arguments ExportInput {W O E D R B K T} _ _ _ _ _ _.
Arguments parser {W O E D R B K T} _.
Arguments access {W O E D R B K T} _.
Arguments codecs {W O E D R B K T} _.
Arguments image {W O E D R B K T} _.
Arguments refuse {W O E D R B K T} _.
Arguments release {W O E D R B K T} _.

Section Input.
  Context {W O E D R B K T : Type}.
  Variable m : export_input W O E D R B K T.
  Local Notation q := (parser m).
  Local Notation fp := (floats (numbers q)).
  Local Notation get := (acquire (access m)).
  Local Notation close := (BufferAccess.release (access m)).
  Local Notation copy := (input_call (codecs m) (CopyBytes Bytes)).
  Local Notation drop := (release m).
  Implicit Types (x y tmp : O) (w ready copied mid closed after : W).

  Definition export_float :=
    with_copy (access m) (codecs m) (image m) (refuse m) drop (float_bytes q).
  Definition from_exports select make :=
    FloatInput q select make drop export_float.

  Definition close_stable := forall i y d mid closed,
    float_payload fp mid y = Some d -> close i None mid closed ->
    float_payload fp closed y = Some d.
  Definition drop_stable := forall y d tmp closed after,
    float_payload fp closed y = Some d -> drop tmp None closed after ->
    float_payload fp after y = Some d.

  (* All facts about the original bytes refer to the acquisition
     world. The release callback is free to observe or install an
     entirely different image, even on a successful parse. *)
  Theorem saved_payload x w y after :
    stable q -> close_stable -> drop_stable ->
    export_float x w (Returned y) after ->
    exists i ready data tmp copied mid closed d,
      get x 0 w (Returned i) ready /\ sampled (image m) i ready data /\
      copy data ready (Returned tmp) copied /\
      float_bytes q x data copied (Returned y) mid /\
      close i None mid closed /\ drop tmp None closed after /\
      spelling (numbers q) data d /\ float_payload fp after y = Some d.
  Proof.
    intros Hfree Hc Hd H.
    apply copy_returned in H as (i & ready & data & tmp & copied & mid & closed &
      Hg & Hsample & Hmake & Hread & Hclose & Hdrop).
    destruct (bytes_payload _ _ _ _ _ _ Hfree Hread) as (d & Hspell & Hpayload).
    have Hlast := Hd _ _ _ _ _ (Hc _ _ _ _ _ Hpayload Hclose) Hdrop.
    exists i,ready,data,tmp,copied,mid,closed,d. tauto.
  Qed.

  Corollary export_values select make :
    stable q -> close_stable -> drop_stable -> buffer_values (from_exports select make).
  Proof.
    intros Hfree Hc Hd x w y after _ H.
    destruct (saved_payload _ _ _ _ Hfree Hc Hd H) as
      (i & ready & data & tmp & copied & mid & closed & d & _ & _ & _ & _ & _ & _ & _ & Hy).
    by exists d.
  Qed.

  Lemma export_complete x w y after :
    export_float x w (Returned y) after ->
    exists i ready data, get x 0 w (Returned i) ready /\ sampled (image m) i ready data /\
      ~In 0 data /\ exists d, spelling (numbers q) data d.
  Proof.
    rewrite /export_float copy_returned.
    intros (i & ready & data & tmp & copied & mid & closed & Hg & Hs & _ & Hread & _).
    apply bytes_returned in Hread as (d & Hspell & _).
    exists i,ready,data. split; first done. split; first done.
    split; first exact (recognized_zero _ _ _ Hspell). by exists d.
  Qed.

  Lemma rejected x w out after :
    (forall i ready data, get x 0 w (Returned i) ready -> sampled (image m) i ready data ->
      In 0 data \/ forall d, ~spelling (numbers q) data d) ->
    export_float x w out after -> exists e, out = Raised e.
  Proof.
    intros Hbad H. destruct out as [y|e]; last by exists e.
    destruct (export_complete _ _ _ _ H) as (i & ready & data & Hg & Hs & Hz & d & Hspell).
    destruct (Hbad i ready data Hg Hs) as [Hin|Hfail]; first contradiction.
    by apply Hfail in Hspell.
  Qed.

  Lemma selected select make x w :
    select w x = Exporter ->
    read_float (from_exports select make) x w = export_float x w.
  Proof. intros He. by rewrite /read_float /from_exports /= He. Qed.

  Corollary export_errors select make x w e after :
    select w x = Exporter ->
    read_float (from_exports select make) x w (Raised e) after <->
      (exists old ready, get x 0 w (Raised old) ready /\ refuse m x old ready e after) \/
      (exists i ready data failed, get x 0 w (Returned i) ready /\
        sampled (image m) i ready data /\ copy data ready (Raised e) failed /\
        close i (Some e) failed after) \/
      (exists i ready data tmp copied mid closed, get x 0 w (Returned i) ready /\
        sampled (image m) i ready data /\ copy data ready (Returned tmp) copied /\
        float_bytes q x data copied (Raised e) mid /\
        close i (Some e) mid closed /\ drop tmp (Some e) closed after).
  Proof.
    intros He. rewrite (selected select make x w He). apply copy_raised.
  Qed.
End Input.
