From Stdlib Require Import List ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Integral Text Codecs
  StringBuffers LongConversion IndexedResult BaseRoundTrip RadixRoundTrip
  IndexedPool IndexedObservation.
Import ListNotations.
Local Open Scope Z_scope.

(* The aliased object is a Unicode subclass containing "0xff\0y".
   The UTF-8 view contains the full string. The radix-zero parser
   consumes only its prefix, independently of the digit limit. *)
Section Alias.
  Context {B : Type}.
  Variable buffers : buffer_model history nat B nat.
  Variable parser : long_model history nat nat.
  Local Notation tm := (strings (codecs buffers)).

  Lemma forged_bytes mid k data cached :
    Text.payload tm mid source = Some forged ->
    utf8_view buffers source mid (Returned (k,data)) cached ->
    data = forged /\ prefix data = BaseLiteral.literal 16 255.
  Proof.
    intros Hs Hv. suff Hdata : data = flat_map utf8_char forged by rewrite Hdata.
    unfold utf8_view in Hv. rewrite Hs in Hv.
    destruct (utf8_cache tm mid source) as [saved|] eqn:Hcache.
    - destruct Hv as (p & _ & [= -> ->] & _).
      exact (utf8_cache_plain tm mid source _ saved Hs Hcache eq_refl).
    - destruct Hv as [_ [Hrel _]]. unfold encode_relation in Hrel. rewrite Hcache in Hrel.
      apply Hrel. right. left. by exists forged.
  Qed.

  Theorem alias_integer n value after :
    cutoff <= Z.abs n ->
    compatible_text (service (alias_plan n)) buffers -> preserves_integer parser ->
    RadixRoundTrip.roundtrip (profile (alias_plan n)) (service (alias_plan n))
      buffers parser source 10 [] (Returned value) after ->
    integer_payload (integers parser) after value = Some 255 /\ n <> 255.
  Proof.
    intros Hlarge Htext Hkeep Hcall.
    destruct (alias_trace n Hlarge) as (_ & _ & Hformat & _).
    apply success in Hcall as (msg & mid & k & data & cached & built & Hmake & Hv & [written Hr] & Hd).
    apply Hformat in Hmake as [[= ->] ->].
    have Hstring : Text.payload tm [Invoke; Warn; Render temporary 10; Drop temporary None]
      source = Some forged by apply Htext.
    have Hprefix := proj2 (forged_bytes _ _ _ _ Hstring Hv). rewrite Hprefix in Hr.
    have Hfaith : faithful parser cached (BaseLiteral.parsed 16 255).
    { apply trusted_parser. left. discriminate. }
    have Hn := proj2 (proj2 (parsed_round_trip parser 16 255 cached value built written
      ltac:(unfold Conversion.valid_base; lia) Hfaith Hr)).
    split; first exact (Hkeep _ _ _ _ _ Hn Hd).
    have Hpow : 256 <= cutoff.
    { change (2^8 <= 2^(1000*30)). apply Z.pow_le_mono_r; lia. }
    intros ->. lia.
  Qed.
End Alias.
