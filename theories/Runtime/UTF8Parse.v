From Stdlib Require Import List ZArith Bool Lia.
From SnakeEyes.Runtime Require Import Result Text Codecs StatefulDecode UTF8Roundtrip.
Import ListNotations.
Local Open Scope Z_scope.

(* Invert the complete parser, including its shortest-form, surrogate
   and upper-bound checks. The incremental parser can return a pending
   suffix and is deliberately outside the final-input equivalence. *)
Lemma continuation_bounds b : between 128 191 b = true -> 128 <= b <= 191.
Proof. unfold between. rewrite andb_true_iff, !Z.leb_le. auto. Qed.

Lemma prefix_restrictions a b c tail :
  invalid_second a (b :: c :: tail) = false ->
  (a = 224 -> 160 <= b) /\ (a = 237 -> b < 160) /\
  (a = 240 -> 144 <= b) /\ (a = 244 -> b < 144).
Proof.
  unfold invalid_second. rewrite andb_true_r, !orb_false_iff, !andb_false_iff.
  rewrite !Z.eqb_neq, !Z.ltb_ge, !Z.leb_gt. lia.
Qed.

Lemma encode_two_bytes a b n :
  194 <= a < 224 -> 128 <= b <= 191 -> n = 64 * (a - 192) + b - 128 ->
  codepoint n /\ surrogate n = false /\ utf8_char n = [a; b].
Proof.
  intros Ha Hb Hn. unfold codepoint, surrogate, utf8_char, continuation.
  split; [lia|]. split; [rewrite andb_false_iff, !Z.leb_gt; lia|].
  rewrite (proj2 (Z.ltb_ge n 128) ltac:(lia)), (proj2 (Z.ltb_lt n 2048) ltac:(lia)).
  pose proof (base64_step n). repeat f_equal; lia.
Qed.

Lemma encode_three_bytes a b c n :
  224 <= a < 240 -> 128 <= b <= 191 -> 128 <= c <= 191 ->
  (a = 224 -> 160 <= b) -> (a = 237 -> b < 160) ->
  n = 64 * (64 * (a - 224) + b - 128) + c - 128 ->
  codepoint n /\ surrogate n = false /\ utf8_char n = [a; b; c].
Proof.
  intros Ha Hb Hc H224 H237 Hn. unfold codepoint, surrogate, utf8_char, continuation.
  split; [lia|]. split; [rewrite andb_false_iff, !Z.leb_gt; lia|].
  rewrite (proj2 (Z.ltb_ge n 128) ltac:(lia)), (proj2 (Z.ltb_ge n 2048) ltac:(lia)),
    (proj2 (Z.ltb_lt n 65536) ltac:(lia)).
  pose proof (base64_step n). pose proof (base64_middle n). repeat f_equal; lia.
Qed.

Lemma encode_four_bytes a b c d n :
  240 <= a <= 244 -> 128 <= b <= 191 -> 128 <= c <= 191 -> 128 <= d <= 191 ->
  (a = 240 -> 144 <= b) -> (a = 244 -> b < 144) ->
  n = 64 * (64 * (64 * (a - 240) + b - 128) + c - 128) + d - 128 ->
  codepoint n /\ surrogate n = false /\ utf8_char n = [a; b; c; d].
Proof.
  intros Ha Hb Hc Hd H240 H244 Hn. unfold codepoint, surrogate, utf8_char, continuation.
  split; [lia|]. split; [rewrite andb_false_iff, !Z.leb_gt; lia|].
  rewrite (proj2 (Z.ltb_ge n 128) ltac:(lia)), (proj2 (Z.ltb_ge n 2048) ltac:(lia)),
    (proj2 (Z.ltb_ge n 65536) ltac:(lia)).
  pose proof (base64_step n). pose proof (base64_middle n). pose proof (base64_top n).
  repeat f_equal; lia.
Qed.

Lemma read8_piece a tail chars extra :
  0 <= a -> read8 a tail = Take chars extra ->
  exists n, chars = [n] /\ codepoint n /\ surrogate n = false /\
    utf8_char n = a :: firstn extra tail.
Proof.
  intros Ha. unfold read8. destruct (a <? 128) eqn:Hone.
  - intros Hread. inversion Hread; subst. exists a. split; [reflexivity|].
    unfold codepoint, surrogate, utf8_char. rewrite Hone. apply Z.ltb_lt in Hone.
    split; [lia|]. split; [rewrite andb_false_iff, !Z.leb_gt; lia|reflexivity].
  - destruct ((a <? 194) || (244 <? a) || invalid_second a tail) eqn:Hguard;
      [discriminate|].
    rewrite !orb_false_iff, !Z.ltb_ge in Hguard.
    destruct Hguard as [[Hlo Hhi] Hprefix].
    destruct (a <? 224) eqn:Htwo.
    + apply Z.ltb_lt in Htwo. destruct tail as [|b tail]; [discriminate|].
      cbn [continuations]. destruct (between 128 191 b) eqn:Hb; [|discriminate].
      intros Hread. inversion Hread; subst. eexists. split; [reflexivity|].
      apply encode_two_bytes; [lia|apply continuation_bounds; assumption|reflexivity].
    + apply Z.ltb_ge in Htwo. destruct tail as [|b [|c tail]].
      1: destruct (a <? 240); discriminate.
      1: destruct (a <? 240); cbn [continuations]; destruct (between 128 191 b); discriminate.
      apply prefix_restrictions in Hprefix as (H224 & H237 & H240 & H244).
      destruct (a <? 240) eqn:Hthree.
      * apply Z.ltb_lt in Hthree. cbn [continuations].
        destruct (between 128 191 b) eqn:Hb; [|discriminate].
        destruct (between 128 191 c) eqn:Hc; [|discriminate].
        intros Hread. inversion Hread; subst. eexists. split; [reflexivity|].
        apply encode_three_bytes; try (apply continuation_bounds; assumption); auto; lia.
      * apply Z.ltb_ge in Hthree. cbn [continuations].
        destruct (between 128 191 b) eqn:Hb; [|discriminate].
        destruct (between 128 191 c) eqn:Hc; [|discriminate].
        destruct tail as [|d tail]; [discriminate|].
        destruct (between 128 191 d) eqn:Hd; [|discriminate].
        intros Hread. inversion Hread; subst. eexists. split; [reflexivity|].
        apply encode_four_bytes; try (apply continuation_bounds; assumption); auto; lia.
Qed.

Lemma scan_complete fuel bytes s rest :
  Forall (fun b => 0 <= b) bytes ->
  scan fuel U8 Native false bytes = Some (s, rest) ->
  rest = [] /\ valid_text s /\ encoding_matches UTF8 s bytes.
Proof.
  revert bytes s rest. induction fuel as [|fuel IH]; intros bytes s rest Hbytes Hscan.
  - destruct bytes; inversion Hscan; subst. repeat split; constructor.
  - destruct bytes as [|a tail].
    + inversion Hscan; subst. repeat split; constructor.
    + inversion Hbytes as [|? ? Ha Htail]; subst.
      cbn [scan read_next] in Hscan.
      destruct (read8 a tail) as [| |chars extra] eqn:Hread; try discriminate.
      destruct (scan fuel U8 Native false (skipn extra tail)) as [[part suffix]|] eqn:Hpart;
        [|discriminate].
      inversion Hscan; subst. destruct (read8_piece _ _ _ _ Ha Hread)
        as (n & -> & Hn & Hscalar & Hchar).
      assert (Hremaining : Forall (fun b => 0 <= b) (skipn extra tail)).
      { rewrite <- (firstn_skipn extra tail) in Htail. apply Forall_app in Htail. tauto. }
      destruct (IH _ _ _ Hremaining Hpart) as (-> & Hvalid & Hplain & Henc).
      split; [reflexivity|]. split; [constructor; assumption|].
      split.
      * cbn [app existsb]. rewrite Hscalar, Hplain. reflexivity.
      * cbn [app flat_map]. rewrite Hchar, <- Henc. cbn [app].
        rewrite firstn_skipn. reflexivity.
Qed.

Theorem parse_utf8_complete bytes s rest :
  Forall (fun b => 0 <= b) bytes ->
  parse U8 Native false bytes = Some (s, rest) <->
    rest = [] /\ valid_text s /\ encoding_matches UTF8 s bytes.
Proof.
  intros Hbytes. split.
  - apply scan_complete. assumption.
  - intros [-> [Hvalid [Hplain ->]]]. apply parse_utf8; assumption.
Qed.

Definition final_utf8 bytes errors := Request bytes errors None false.

Section Compatibility.
  Context {W O E : Type}.
  Variable decoded : decoder_model W O E.
  Variable ordinary : codec_model W O E.

  (* Shared effects and text interpretation suffice. In particular,
     consistency does not assume either API's decode postcondition. *)
  Definition shared_utf8 :=
    StatefulDecode.strings decoded = Codecs.strings ordinary /\
    (forall w bytes errors, strict_handler ordinary w UTF8 errors ->
      strict decoded w U8 (final_utf8 bytes errors)) /\
    (forall w bytes errors out after,
      StatefulDecode.decode_effect decoded U8 (final_utf8 bytes errors) w out None after ->
      Codecs.decode_effect ordinary UTF8 errors bytes w out after).

  Theorem final_utf8_call bytes errors w out written after :
    shared_utf8 -> Forall (fun b => 0 <= b) bytes ->
    decode decoded U8 (final_utf8 bytes errors) w out written after ->
    written = None /\ decode_call ordinary UTF8 errors bytes w out after.
  Proof.
    intros (Htext & Hstrict & Heffect) Hbytes (Hstep & Hwritten & Hresult).
    destruct written as [n|]; [destruct Hwritten as [Hbad _]; discriminate|].
    split; [reflexivity|]. split; [apply Heffect; assumption|].
    destruct out as [obj|err]; [|exact I].
    destruct Hresult as [_ [s [Hview Hparse]]]. exists s. split.
    - rewrite <- Htext. assumption.
    - change (match parse U8 Native false bytes with
              | Some (expected, _) => s = expected /\ (@None Z) = None
              | None => ~ strict decoded w U8 (final_utf8 bytes errors)
              end) in Hparse.
      destruct (parse U8 Native false bytes) as [[expected rest]|] eqn:Hp.
      + destruct Hparse as [-> _]. intros _.
        apply (parse_utf8_complete _ _ _ Hbytes) in Hp. tauto.
      + intros [Hhandler|Hvalid].
        * exfalso. apply Hparse, Hstrict. assumption.
        * exfalso. exact (malformed_utf8 _ Hp Hvalid).
  Qed.
End Compatibility.

(* Give the stateful model the ordinary codec's effects on final UTF-8
   inputs, keeping incremental writes and other widths in its own model. *)
Definition shared_decoder {W O E} (ordinary : codec_model W O E)
    (base : decoder_model W O E) : decoder_model W O E :=
  {| StatefulDecode.strings := Codecs.strings ordinary;
     strict := fun w enc req =>
       match enc, initial req, counted req with
       | U8, None, false => strict_handler ordinary w UTF8 (errors req)
       | _, _, _ => strict base w enc req
       end;
     StatefulDecode.decode_effect := fun enc req w out written after =>
       match enc, initial req, counted req with
       | U8, None, false => Codecs.decode_effect ordinary UTF8 (errors req) (input req) w out after
       | _, _, _ => StatefulDecode.decode_effect base enc req w out written after
       end |}.

Lemma shared_decoder_compatible {W O E} (ordinary : codec_model W O E)
    (base : decoder_model W O E) :
  shared_utf8 (shared_decoder ordinary base) ordinary.
Proof. repeat split; intros; assumption. Qed.
