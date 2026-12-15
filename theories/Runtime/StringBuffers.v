From Stdlib Require Import List ZArith Bool.
From SnakeEyes.Runtime Require Import Result Text Codecs.
Local Open Scope Z_scope.

Inductive source := BytesView | ArrayView | UTF8View.
Inductive problem := ExpectedBytes | ExpectedText | MissingOutput | EmbeddedNUL | Surrogate.

(* B denotes a buffer identity. A binding interprets it as an address.
   A cached representation may be shared with the string itself. *)
Record buffer_model (W O B E : Type) := {
  codecs : codec_model W O E;
  location : source -> W -> O -> option B;
  fail : problem -> W -> E -> W -> Prop;
  cache : O -> W -> api_result B E -> W -> Prop;
  commit : O -> text -> W -> W -> Prop
}.
Arguments codecs {W O B E} _.
Arguments location {W O B E} _.
Arguments fail {W O B E} _.
Arguments cache {W O B E} _.
Arguments commit {W O B E} _.

Definition available {A} (saved : option A) := match saved with Some _ => true | _ => false end.
Definition encoded_size {B E} (out : api_result (B * text) E) :=
  match out with Returned (_, data) => character_count data | Raised _ => -1 end.

Section Buffers.
  Context {W O B E : Type}.
  Variable model : buffer_model W O B E.
  Let cm := codecs model.
  Let tm := strings cm.
  Local Notation result := (api_result (B * text) E).

  Definition reject {A} why w (out : api_result A E) after :=
    exists e, out = Raised e /\ fail model why w e after.

  Definition bytes_view x w (out : result) after :=
    match buffer cm Bytes w x with
    | None => reject ExpectedBytes w out after
    | Some data => exists k, location model BytesView w x = Some k /\
                             out = Returned (k,data) /\ after = w
    end.

  Definition array_view w x k data :=
    buffer cm ByteArray w x = Some data /\ location model ArrayView w x = Some k.

  (* The private write loan covers a fixed-size array and its extra
     terminator. Neither a resize nor an address change is allowed. *)
  Definition updated x k (old : text) w data after :=
    length data = length old /\ commit model x data w after /\ array_view after x k data.

  Definition utf8_view x w (out : result) after :=
    match payload tm w x with
    | None => reject ExpectedText w out after
    | Some s =>
        if existsb surrogate s then reject Surrogate w out after
        else let data := flat_map utf8_char s in
          match location model UTF8View w x with
          | Some k => out = Returned (k,data) /\ after = w
          | None =>
              match out with
              | Returned (k,bytes) => cache model x w (Returned k) after /\ bytes = data /\
                  location model UTF8View after x = Some k /\ payload tm after x = Some s
              | Raised e => cache model x w (Raised e) after
              end
          end
    end.

  Lemma cached_utf8 x w k bytes mid out after :
    utf8_view x w (Returned (k,bytes)) mid -> utf8_view x mid out after ->
    out = Returned (k,bytes) /\ after = mid.
  Proof.
    unfold utf8_view. destruct (payload tm w x) as [s|] eqn:Hs;
      [|intros [e [H _]]; discriminate].
    destruct (existsb surrogate s) eqn:Hok; [intros [e [H _]]; discriminate|].
    destruct (location model UTF8View w x) as [ptr|] eqn:Hk.
    - intros [H ->]. injection H as -> ->. rewrite Hs, Hok, Hk. auto.
    - intros [_ [-> [Hptr Htext]]]. rewrite Htext, Hok, Hptr. auto.
  Qed.

  (* PyBytes_AsStringAndSize writes the data pointer before it checks
     for an embedded NUL. An optional write of None preserves the slot. *)
  Definition bytes_size x (has_data has_size : bool) w (out : api_result unit E)
      (written : option (B * text)) (size : option Z) after :=
    if has_data then
      match buffer cm Bytes w x with
      | None => reject ExpectedBytes w out after /\ written = None /\ size = None
      | Some data => exists k, location model BytesView w x = Some k /\
          written = Some (k,data) /\
          if has_size then
            out = Returned tt /\ size = Some (character_count data) /\ after = w
          else size = None /\
            if existsb (Z.eqb 0) data then reject EmbeddedNUL w out after
            else out = Returned tt /\ after = w
      end
    else reject MissingOutput w out after /\ written = None /\ size = None.

  Lemma counted_bytes x w data out written size after :
    buffer cm Bytes w x = Some data ->
    bytes_size x true true w out written size after ->
    exists k, written = Some (k,data) /\ out = Returned tt /\
              size = Some (character_count data) /\ after = w.
  Proof.
    intros Hb. unfold bytes_size. rewrite Hb. intros [k [_ H]]. eauto.
  Qed.

  Lemma embedded_nul x w data out written size after :
    buffer cm Bytes w x = Some data -> In 0 data ->
    bytes_size x true false w out written size after ->
    exists k e, written = Some (k,data) /\ out = Raised e /\ fail model EmbeddedNUL w e after.
  Proof.
    intros Hb Hnul. unfold bytes_size. rewrite Hb.
    assert (H : existsb (Z.eqb 0) data = true).
    { apply existsb_exists. exists 0. auto. }
    rewrite H. intros [k [_ [-> [_ [e [-> He]]]]]]. eauto.
  Qed.
End Buffers.
