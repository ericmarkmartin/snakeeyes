From Stdlib Require Import List ZArith Bool Lia.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs StatefulDecode CharMap.
Import ListNotations.
Local Open Scope Z_scope.

(* Check the shortest possible sequence and the surrogate and Unicode
   limits at the second octet. The remaining octets are ordinary base-64
   digits prefixed by 10. *)
Lemma valid_prefix a b tail :
  194 <= a <= 244 ->
  (a = 224 -> 160 <= b) -> (a = 237 -> b < 160) ->
  (a = 240 -> 144 <= b) -> (a = 244 -> b < 144) ->
  ((a <? 194) || (244 <? a) || invalid_second a (b :: tail)) = false.
Proof.
  intros Ha H224 H237 H240 H244. unfold invalid_second.
  rewrite !orb_false_iff. repeat split.
  - apply Z.ltb_ge. lia.
  - apply Z.ltb_ge. lia.
  - rewrite andb_false_iff, Z.eqb_neq, Z.ltb_ge. lia.
  - apply andb_false_iff. left. rewrite andb_false_iff, Z.eqb_neq, Z.leb_gt. lia.
  - rewrite andb_false_iff, Z.eqb_neq, Z.ltb_ge. lia.
  - rewrite andb_false_iff, Z.eqb_neq, Z.leb_gt. lia.
Qed.

Lemma base64_step n : n = 64 * (n / 64) + n mod 64 /\ 0 <= n mod 64 < 64.
Proof. split; [apply Z.div_mod|apply Z.mod_pos_bound]; lia. Qed.

Lemma base64_middle n : n / 64 = 64 * (n / 4096) + (n / 64) mod 64 /\
                         0 <= (n / 64) mod 64 < 64.
Proof. pose proof (base64_step (n / 64)) as H. rewrite Z.div_div in H by lia. exact H. Qed.

Lemma base64_top n : n / 4096 = 64 * (n / 262144) + (n / 4096) mod 64 /\
                      0 <= (n / 4096) mod 64 < 64.
Proof. pose proof (base64_step (n / 4096)) as H. rewrite Z.div_div in H by lia. exact H. Qed.

Lemma continuation_ok n : between 128 191 (continuation n) = true.
Proof. pose proof (base64_step n) as Hlo. unfold between, continuation. rewrite andb_true_iff, !Z.leb_le. lia. Qed.

Lemma read_two n rest :
  128 <= n < 2048 ->
  read8 (192 + n / 64) (continuation n :: rest) = Take [n] 1.
Proof.
  intros H. pose proof (base64_step n) as Hlo. unfold read8.
  rewrite valid_prefix by lia.
  assert (H1 : (192 + n / 64 <? 128) = false) by (apply Z.ltb_ge; lia).
  assert (H2 : (192 + n / 64 <? 224) = true) by (apply Z.ltb_lt; lia).
  rewrite H1, H2. cbn [continuations]. rewrite continuation_ok.
  unfold continuation. f_equal. f_equal. lia.
Qed.

Lemma read_three n rest :
  2048 <= n < 65536 -> surrogate n = false ->
  read8 (224 + n / 4096) (continuation (n / 64) :: continuation n :: rest) = Take [n] 2.
Proof.
  intros H Hplain. pose proof (base64_step n) as Hlo. pose proof (base64_middle n) as Hmid.
  unfold surrogate in Hplain.
  rewrite andb_false_iff, !Z.leb_gt in Hplain.
  unfold read8. rewrite valid_prefix by (unfold continuation; lia).
  assert (H1 : (224 + n / 4096 <? 128) = false) by (apply Z.ltb_ge; lia).
  assert (H2 : (224 + n / 4096 <? 224) = false) by (apply Z.ltb_ge; lia).
  assert (H3 : (224 + n / 4096 <? 240) = true) by (apply Z.ltb_lt; lia).
  rewrite H1, H2, H3. cbn [continuations]. rewrite !continuation_ok.
  unfold continuation. f_equal. f_equal. lia.
Qed.

Lemma read_four n rest :
  65536 <= n <= 1114111 ->
  read8 (240 + n / 262144)
    (continuation (n / 4096) :: continuation (n / 64) :: continuation n :: rest) = Take [n] 3.
Proof.
  intros H. pose proof (base64_step n) as Hlo. pose proof (base64_middle n) as Hmid. pose proof (base64_top n) as Hhi.
  unfold read8. rewrite valid_prefix by (unfold continuation; lia).
  assert (H1 : (240 + n / 262144 <? 128) = false) by (apply Z.ltb_ge; lia).
  assert (H2 : (240 + n / 262144 <? 224) = false) by (apply Z.ltb_ge; lia).
  assert (H3 : (240 + n / 262144 <? 240) = false) by (apply Z.ltb_ge; lia).
  rewrite H1, H2, H3. cbn [continuations]. rewrite !continuation_ok.
  unfold continuation. f_equal. f_equal. lia.
Qed.


Lemma read_encoded c rest :
  codepoint c -> surrogate c = false ->
  exists a extra, utf8_char c = a :: extra /\
    read8 a (extra ++ rest) = Take [c] (length extra).
Proof.
  unfold codepoint, utf8_char. intros H Hplain.
  destruct (c <? 128) eqn:H1.
  - exists c, []. split; [reflexivity|]. unfold read8. rewrite H1. reflexivity.
  - apply Z.ltb_ge in H1. destruct (c <? 2048) eqn:H2.
    + apply Z.ltb_lt in H2. eexists _, _. split; [reflexivity|].
      apply read_two. lia.
    + apply Z.ltb_ge in H2. destruct (c <? 65536) eqn:H3.
      * apply Z.ltb_lt in H3. eexists _, _. split; [reflexivity|].
        apply read_three; [lia|assumption].
      * apply Z.ltb_ge in H3. eexists _, _. split; [reflexivity|].
        apply read_four. lia.
Qed.

Lemma scan_encoded s fuel partial :
  valid_text s -> existsb surrogate s = false ->
  (length (flat_map utf8_char s) <= fuel)%nat ->
  scan fuel U8 Native partial (flat_map utf8_char s) = Some (s, []).
Proof.
  revert fuel. induction s as [|c s IH]; intros fuel Hvalid Hplain Hlen.
  - destruct fuel; reflexivity.
  - inversion Hvalid as [|? ? Hc Hs]; subst.
    cbn [existsb] in Hplain. apply orb_false_iff in Hplain. destruct Hplain as [Hplain Hrest].
    destruct (read_encoded c (flat_map utf8_char s) Hc Hplain) as (a & extra & He & Hr).
    cbn [flat_map] in *. rewrite He in Hlen |- *. rewrite length_app in Hlen.
    destruct fuel as [|fuel]; [simpl in Hlen; lia|].
    cbn [app scan read_next]. rewrite Hr, skipn_app, skipn_all, Nat.sub_diag.
    cbn [app skipn]. rewrite (IH fuel Hs Hrest); [reflexivity|]. simpl in Hlen. lia.
Qed.

Theorem parse_utf8 s partial :
  valid_text s -> existsb surrogate s = false ->
  parse U8 Native partial (flat_map utf8_char s) = Some (s, []).
Proof.
  intros Hs Hplain. unfold parse. cbn [skip_mark effective detect skipn].
  apply scan_encoded; auto.
Qed.

Corollary malformed_utf8 bytes :
  parse U8 Native false bytes = None -> ~ decodable UTF8 bytes.
Proof.
  intros Hbad [s [Hvalid [Hplain ->]]].
  rewrite (parse_utf8 s false Hvalid Hplain) in Hbad. discriminate.
Qed.

Corollary utf8_unique s t bytes :
  valid_text s -> valid_text t ->
  encoding_matches UTF8 s bytes -> encoding_matches UTF8 t bytes -> s = t.
Proof.
  intros Hs Ht [Hplain ->] [Hplain' He].
  pose proof (parse_utf8 s false Hs Hplain) as H.
  rewrite He, (parse_utf8 t false Ht Hplain') in H. congruence.
Qed.


Section Roundtrip.
  Context {W O E : Type}.
  Variable model : charmap_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Let cm := codecs model.
  Let tm := Codecs.strings cm.

  Definition from_utf8 encoded := from_encoded model encoded None None.
  Definition roundtrip x s :=
    chain (encode cm UTF8 None x s)
      (fun encoded => cleanup release encoded (from_utf8 encoded)).

  (* The new reference obtained by decoding keeps its view when the
     temporary bytes object is released. *)
  Definition release_preserves_decoded :=
    forall encoded mid result built s after,
      from_utf8 encoded mid (Returned result) built ->
      string_view tm built result s -> release encoded None built after ->
      string_view tm after result s.

  Lemma decode_encoded s w obj result after :
    valid_text s -> existsb surrogate s = false ->
    buffer cm Bytes w obj = Some (flat_map utf8_char s) ->
    from_utf8 obj w (Returned result) after ->
    string_view tm after result s.
  Proof.
    intros Hvalid Hplain Hb. pose proof (parse_utf8 s false Hvalid Hplain) as Hparse.
    unfold from_utf8, from_encoded. fold cm. rewrite Hb.
    destruct (flat_map utf8_char s).
    - injection Hparse as <-. intros [_ H]. exact H.
    - intros [_ [t [Ht Hview]]]. rewrite <- (Hview eq_refl _ Hparse). exact Ht.
  Qed.

  Lemma roundtrip_return x s w result after :
    release_preserves_decoded -> string_view tm w x s -> utf8_exact cm w x s ->
    roundtrip x s w (Returned result) after -> string_view tm after result s.
  Proof.
    intros Hstable Hview Hexact H.
    apply chain_returned in H. destruct H as (obj & mid & Henc & built & Hdec & Hreleased).
    destruct Henc as [_ [bytes [Hb Hrel]]].
    destruct (encode_utf8_exact cm w x s bytes Hview Hexact Hrel) as [Hplain ->].
    eapply Hstable; [exact Hdec| |exact Hreleased].
    eapply decode_encoded; [exact (proj2 Hview)|eassumption|eassumption|eassumption].
  Qed.

  Lemma roundtrip_rejected x s w out after :
    utf8_cache tm w x = None -> strict_handler cm w UTF8 None ->
    existsb surrogate s = true ->
    roundtrip x s w out after ->
    exists e, out = Raised e /\ encode cm UTF8 None x s w (Raised e) after.
  Proof.
    intros Hcache Hstrict Hbad [[obj|e] [mid [Henc H]]].
    - destruct Henc as [_ [bytes [_ Hrel]]]. unfold encode_relation in Hrel.
      fold tm in Hrel. rewrite Hcache in Hrel.
      destruct (Hrel (or_introl Hstrict)). congruence.
    - destruct H as [-> ->]. eauto.
  Qed.
End Roundtrip.
