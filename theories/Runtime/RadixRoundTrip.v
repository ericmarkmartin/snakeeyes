From Stdlib Require Import ZArith List Bool ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Codecs IndexedInteger
  Conversion IndexedResult BaseLiteral BaseRoundTrip Integral.
Require SnakeEyes.Runtime.LongConversion.
Require SnakeEyes.Runtime.StringBuffers.
Require SnakeEyes.Runtime.FormatStream.
Import ListNotations.
Local Open Scope Z_scope.

(* Passing NULL for the length exposes only the prefix before the
   first zero byte to PyLong_FromString. A replaced decimal helper
   can return Unicode containing such a byte. *)
Definition prefix := FormatStream.c_prefix.

Lemma prefix_full s : ~In 0 s -> prefix s = s.
Proof.
  induction s as [|c tail IH]; first done. intros H.
  have Hne : c <> 0 by intros He; apply H; by left.
  cbn [prefix FormatStream.c_prefix]. rewrite (proj2 (Z.eqb_neq _ _) Hne).
  f_equal. apply IH. by intros Htail; apply H; right.
Qed.

Section RoundTrip.
  Context {W O B E : Type}.
  Variable m : indexed_integer W O E.
  Variable f : formatter W O E.
  Variable buffers : StringBuffers.buffer_model W O B E.
  Variable parser : LongConversion.long_model W O E.
  Local Notation tm := (strings (StringBuffers.codecs buffers)).
  Local Notation view := (StringBuffers.utf8_view buffers).
  Local Notation drop := (LongConversion.release parser).
  Local Notation ints := (LongConversion.integers parser).
  Implicit Types (k : B) (x tmp msg value : O) (w mid cached built after : W) (n b : Z).

  Definition read (data : text) : effect W O E :=
    fun w out after => exists written,
      LongConversion.from_string parser (prefix data) 0 w out after written.

  Definition use_text msg := chain (view msg) (fun r => read (snd r)).
  Definition roundtrip x b :=
    chain (to_base m f x b) (fun msg => cleanup drop msg (use_text msg)).

  Lemma success x b w value after :
    roundtrip x b w (Returned value) after <->
    exists msg mid k data cached built,
      to_base m f x b w (Returned msg) mid /\
      view msg mid (Returned (k,data)) cached /\
      read data cached (Returned value) built /\ drop msg None built after.
  Proof.
    rewrite /roundtrip chain_returned. split.
    - intros (msg & mid & Hmake & built & Huse & Hd).
      apply chain_returned in Huse as ([k data] & cached & Hv & Hr).
      by exists msg,mid,k,data,cached,built.
    - intros (msg & mid & k & data & cached & built & Hmake & Hv & Hr & Hd).
      exists msg,mid. split; first done. exists built. split; last done.
      apply chain_returned. by exists (k,data),cached.
  Qed.

  Lemma failure x b w e after :
    roundtrip x b w (Raised e) after <->
    to_base m f x b w (Raised e) after \/
    exists msg mid ready, to_base m f x b w (Returned msg) mid /\
      (view msg mid (Raised e) ready \/
       exists k data cached, view msg mid (Returned (k,data)) cached /\
         read data cached (Raised e) ready) /\
      drop msg (Some e) ready after.
  Proof.
    rewrite /roundtrip chain_raised. split; intros [H|H]; try by left.
    - destruct H as (msg & mid & Hmake & ready & Huse & Hd).
      right. exists msg,mid,ready. split; first done. split; last done.
      apply chain_raised in Huse as [Hv | ([k data] & cached & Hv & Hr)]; first by left.
      right. by exists k,data,cached.
    - destruct H as (msg & mid & ready & Hmake & Huse & Hd).
      right. exists msg,mid. split; first done. exists ready. split; last done.
      apply chain_raised. destruct Huse as [Hv|(k & data & cached & Hv & Hr)]; first by left.
      right. by exists (k,data),cached.
  Qed.

  Lemma format_failure x b w e after :
    effect_at (to_base m f x b) w (Raised e) after ->
    effect_at (roundtrip x b) w (Raised e) after.
  Proof. apply chain_error_at. Qed.

  Lemma view_failure x b w msg mid e ready after :
    effect_at (to_base m f x b) w (Returned msg) mid ->
    effect_at (view msg) mid (Raised e) ready ->
    (forall last, drop msg (Some e) ready last <-> last = after) ->
    effect_at (roundtrip x b) w (Raised e) after.
  Proof.
    intros Hmake Hv Hd. eapply chain_success_at; first exact Hmake.
    apply (cleanup_at _ _ _ _ _ ready); last done. by apply chain_error_at.
  Qed.

  Lemma parsed_answer x b w msg mid k data cached out built after :
    effect_at (to_base m f x b) w (Returned msg) mid ->
    effect_at (view msg) mid (Returned (k,data)) cached ->
    effect_at (read data) cached out built ->
    (forall last, drop msg (pending out) built last <-> last = after) ->
    effect_at (roundtrip x b) w out after.
  Proof.
    intros Hmake Hv Hr Hd. eapply chain_success_at; first exact Hmake.
    apply (cleanup_at _ _ _ _ _ built); last done. eapply chain_success_at; first exact Hv.
    exact Hr.
  Qed.

  Definition compatible_text :=
    forall mid msg s, string_payload f mid msg = Some s -> Text.payload tm mid msg = Some s.

  Definition preserves_integer :=
    forall msg value n built after, integer_payload ints built value = Some n ->
      drop msg None built after -> integer_payload ints after value = Some n.

  Lemma cached_literal b n mid msg k data cached :
    valid_base b -> Text.payload tm mid msg = Some (literal b n) ->
    view msg mid (Returned (k,data)) cached -> prefix data = literal b n.
  Proof.
    intros Hb Hs Hv.
    destruct (literal_bytes b n Hb) as [Hbytes [Henc Hnul]].
    suff Hdata : data = flat_map utf8_char (literal b n).
    { by rewrite Hdata Hbytes (prefix_full _ Hnul). }
    unfold StringBuffers.utf8_view in Hv. rewrite Hs in Hv.
    destruct (utf8_cache tm mid msg) as [saved|] eqn:Hcache.
    - destruct Hv as (p & _ & [= -> ->] & _).
      exact (utf8_cache_plain tm mid msg _ saved Hs Hcache Henc).
    - destruct Hv as [_ [Hrel _]]. unfold encode_relation in Hrel. rewrite Hcache in Hrel.
      apply Hrel. right. left. by exists (flat_map utf8_char (literal b n)).
  Qed.

  (* Trust in the decimal-to-integer helper concerns the world when
     parsing begins, after completing index cleanup and the UTF-8 view. *)
  Definition parser_ready x b w n :=
    forall msg mid k data cached, to_base m f x b w (Returned msg) mid ->
      view msg mid (Returned (k,data)) cached ->
      LongConversion.faithful parser cached (parsed b n).

  Theorem returned_integer x b w tmp n found value after :
    preserves_text m f -> compatible_text -> preserves_integer ->
    effect_at (index m x) w (Returned (tmp,n)) found ->
    canonical_at f found tmp b n -> parser_ready x b w n ->
    roundtrip x b w (Returned value) after ->
    integer_payload ints after value = Some n.
  Proof.
    intros Hstable Htext Hkeep Hi Hformat Hparser Hcall.
    apply success in Hcall as
      (msg & mid & k & data & cached & built & Hmake & Hv & [written Hr] & Hd).
    have Hb := proj1 (base_value m f x b w msg mid Hstable Hmake).
    have Hmsg := canonical_value m f x b tmp n w found msg mid Hstable Hi Hformat Hmake.
    rewrite (cached_literal b n mid msg k data cached Hb (Htext _ _ _ Hmsg) Hv) in Hr.
    have Hfaith := Hparser msg mid k data cached Hmake Hv.
    have Hn := proj2 (proj2 (parsed_round_trip parser b n cached value built written Hb Hfaith Hr)).
    exact (Hkeep msg value n built after Hn Hd).
  Qed.

  Corollary nondecimal_integer x b w tmp n found value after :
    b <> 10 -> preserves_text m f -> compatible_text -> preserves_integer ->
    effect_at (index m x) w (Returned (tmp,n)) found ->
    roundtrip x b w (Returned value) after ->
    integer_payload ints after value = Some n.
  Proof.
    intros Hb Hstable Htext Hkeep Hi.
    apply (returned_integer x b w tmp n found value after Hstable Htext Hkeep Hi).
    - by left; left.
    - intros msg mid k data cached Hmake Hv. apply trusted_parser. by left.
  Qed.
End RoundTrip.
