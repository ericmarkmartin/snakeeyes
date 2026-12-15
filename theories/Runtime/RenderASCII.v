From Stdlib Require Import List Bool ZArith Lia String ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Representation.
Require SnakeEyes.Runtime.Metadata.
Import ListNotations.
Local Open Scope Z_scope.

Definition all_ascii (s : text) := forallb (fun n => n <? 128) s.
Definition backslash_mode := Some (Metadata.ascii "backslashreplace"%string).

Lemma decodable_ascii data :
  Forall ascii_range data -> decodable ASCII data.
Proof.
  intros Hdata. exists data. split.
  - unfold valid_text. eapply Forall_impl; [|exact Hdata].
    unfold ascii_range, codepoint. intros n Hn. lia.
  - split; last done. eapply Forall_impl; [|exact Hdata].
    unfold ascii_range. intros n Hn. lia.
Qed.

Section Copy.
  Context {W O E : Type}.
  Variable cm : codec_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.

  (* In the pinned interpreter the ASCII encoder implements the
     backslash replacement mode directly. The caller supplies the
     predicted bytes and the encoder must establish that prediction. *)
  Definition encode_backslash obj data w out after :=
    encode_effect cm ASCII backslash_mode obj w out after /\
    match out with
    | Returned raw => buffer cm Bytes after raw = Some data
    | Raised _ => True
    end.

  Definition decode_buffer raw data w out after :=
    buffer cm Bytes w raw = Some data /\ decode_call cm ASCII None data w out after.

  Definition copy_path obj data :=
    chain (cleanup release obj (encode_backslash obj data))
      (fun raw => cleanup release raw (decode_buffer raw data)).

  (* These laws are needed only for the independently rooted results
     that survive a particular cleanup. *)
  Definition keep_encoded :=
    forall obj data w raw mid after,
      encode_backslash obj data w (Returned raw) mid -> release obj None mid after ->
      buffer cm Bytes after raw = Some data.

  Definition keep_decoded :=
    forall raw data w y mid after,
      decode_buffer raw data w (Returned y) mid -> release raw None mid after ->
      string_view (strings cm) mid y data -> string_view (strings cm) after y data.

  Lemma copy_path_success obj data w y after :
    keep_decoded -> Forall ascii_range data ->
    copy_path obj data w (Returned y) after -> string_view (strings cm) after y data.
  Proof.
    intros Hkeep Hrange Hcopy. apply chain_returned in Hcopy.
    destruct Hcopy as (raw & mid & _ & last & Hdecode & Hrelease).
    apply (Hkeep raw data mid y last after Hdecode Hrelease).
    destruct Hdecode as [_ [_ [s [Hs Hlaw]]]].
    specialize (Hlaw (or_intror (decodable_ascii data Hrange))).
    destruct Hlaw as [_ ->]. exact Hs.
  Qed.

  Lemma copy_path_failure obj data w e after :
    copy_path obj data w (Raised e) after <->
      (exists mid, encode_backslash obj data w (Raised e) mid /\ release obj (Some e) mid after) \/
      (exists raw first second last, encode_backslash obj data w (Returned raw) first /\
        release obj None first second /\ decode_buffer raw data second (Raised e) last /\
        release raw (Some e) last after).
  Proof.
    rewrite /copy_path chain_raised. split.
    - intros [H | (raw & second & (first & Henc & Hfirst) & last & Hdec & Hlast)].
      + by left.
      + right. by exists raw,first,second,last.
    - intros [H | (raw & first & second & last & Henc & Hfirst & Hdec & Hlast)].
      + by left.
      + right. exists raw, second. split; [by exists first|by exists last].
  Qed.
End Copy.

Section Render.
  Context {W O E : Type}.
  Variable model : render_model W O E.
  Let cm := codecs model.

  Lemma repr_string arg w obj after :
    repr_call model arg w (Returned obj) after ->
    exists s, string_view (strings cm) after obj s.
  Proof.
    intros [[[]|e] [mid [_ Hbody]]]; last by destruct Hbody as [Hbad _]; discriminate.
    destruct arg as [x|].
    - destruct Hbody as [[y|e] [next [_ Hvalid]]]; last by destruct Hvalid as [Hbad _]; discriminate.
      inversion Hvalid as [Hgood|]; subst. unfold expected in Hgood.
      by destruct (has_repr model mid x).
    - exists null_text. apply Hbody.
  Qed.

  Definition copy_refines release :=
    forall obj data w out after,
      copy_path cm release obj data w out after -> ascii_copy model obj data w out after.
End Render.
