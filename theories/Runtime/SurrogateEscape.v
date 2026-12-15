From Stdlib Require Import List ZArith Bool Lia.
From SnakeEyes.Runtime Require Import Text StatefulDecode PathConversion.
Import ListNotations.
Local Open Scope Z_scope.

(* UTF-8 with surrogateescape, over a NUL-free byte string. Use the
   incremental decoder for valid characters. An invalid or incomplete
   sequence escapes one byte before attempting to resynchronize. *)
Definition octet c := 0 < c < 256.
Definition accepted c := negb (surrogate c) || raw_surrogate c.
Definition usable c := 0 < c <= 1114111 /\ accepted c = true.

Definition one c rest :=
  match read8 c rest with
  | Take [u] extra => (u, extra)
  | _ => (56320 + c, 0%nat)
  end.

Fixpoint decode_n (fuel : nat) (bytes : text) : text :=
  match fuel, bytes with
  | S n, c :: rest =>
      let '(u, extra) := one c rest in
      u :: decode_n n (skipn extra rest)
  | _, _ => []
  end.

Definition decode s := decode_n (length s) s.

Fixpoint invalid (s : text) : option nat :=
  match s with
  | [] => None
  | c :: tail => if accepted c then option_map S (invalid tail) else Some 0%nat
  end.

Lemma scalar c :
  0 < c <= 1114111 -> (c < 55296 \/ 57343 < c) ->
  usable c /\ fs_char c = utf8_char c.
Proof.
  intros Hrange Hscalar. unfold usable, accepted, fs_char, raw_surrogate, surrogate.
  destruct (Z.leb_spec 55296 c), (Z.leb_spec c 57343),
           (Z.leb_spec 56448 c), (Z.leb_spec c 56575); simpl; try lia; auto.
Qed.

Local Lemma unpack a b :
  128 <= b <= 191 ->
  (64 * a + b - 128) / 64 = a /\ continuation (64 * a + b - 128) = b.
Proof.
  intros H. unfold continuation.
  pose proof (Z.div_mod (64 * a + b - 128) 64 ltac:(lia)).
  pose proof (Z.mod_pos_bound (64 * a + b - 128) 64 ltac:(lia)). lia.
Qed.

Local Lemma two a b :
  194 <= a < 224 -> 128 <= b <= 191 ->
  let u := 64 * (a - 192) + b - 128 in
  usable u /\ fs_char u = [a;b].
Proof.
  intros Ha Hb u. destruct (scalar u ltac:(unfold u; lia) ltac:(unfold u; lia)) as [Hu ->].
  split; [assumption|]. unfold utf8_char.
  destruct (Z.ltb_spec u 128), (Z.ltb_spec u 2048); try (unfold u in *; lia).
  destruct (unpack (a-192) b Hb) as [Hd Hc]. unfold u. rewrite Hd,Hc. f_equal. lia.
Qed.

Local Lemma three a b c :
  224 <= a < 240 -> 128 <= b <= 191 -> 128 <= c <= 191 ->
  (a = 224 -> 160 <= b) -> (a = 237 -> b < 160) ->
  let x := 64 * (a - 224) + b - 128 in
  let u := 64 * x + c - 128 in
  usable u /\ fs_char u = [a;b;c].
Proof.
  intros Ha Hb Hc Hlo Hsur x u.
  assert (Hu : 2048 <= u < 65536) by (unfold u,x; lia).
  assert (Hs : u < 55296 \/ 57343 < u) by (unfold u,x; lia).
  destruct (scalar u ltac:(lia) Hs) as [H ->]. split; [assumption|]. unfold utf8_char.
  destruct (Z.ltb_spec u 128), (Z.ltb_spec u 2048), (Z.ltb_spec u 65536); try lia.
  destruct (unpack x c Hc) as [Hdc Hcc]. destruct (unpack (a-224) b Hb) as [Hdb Hcb].
  change (u / 64 = x) in Hdc. change (continuation u = c) in Hcc.
  change (x / 64 = a - 224) in Hdb. change (continuation x = b) in Hcb.
  replace (u / 4096) with (u / 64 / 64) by (rewrite Z.div_div by lia; reflexivity).
  rewrite Hdc,Hdb,Hcb,Hcc. f_equal. lia.
Qed.

Local Lemma four a b c d :
  240 <= a <= 244 -> 128 <= b <= 191 -> 128 <= c <= 191 -> 128 <= d <= 191 ->
  (a = 240 -> 144 <= b) -> (a = 244 -> b < 144) ->
  let x := 64 * (a - 240) + b - 128 in
  let y := 64 * x + c - 128 in
  let u := 64 * y + d - 128 in
  usable u /\ fs_char u = [a;b;c;d].
Proof.
  intros Ha Hb Hc Hd Hlo Hhi x y u.
  assert (Hu : 65536 <= u <= 1114111) by (unfold u,y,x; lia).
  destruct (scalar u ltac:(lia) ltac:(lia)) as [H ->]. split; [assumption|]. unfold utf8_char.
  destruct (Z.ltb_spec u 128), (Z.ltb_spec u 2048), (Z.ltb_spec u 65536); try lia.
  destruct (unpack y d Hd) as [Hdd Hcd]. destruct (unpack x c Hc) as [Hdc Hcc].
  destruct (unpack (a-240) b Hb) as [Hdb Hcb].
  change (u / 64 = y) in Hdd. change (continuation u = d) in Hcd.
  change (y / 64 = x) in Hdc. change (continuation y = c) in Hcc.
  change (x / 64 = a - 240) in Hdb. change (continuation x = b) in Hcb.
  replace (u / 262144) with (u / 4096 / 64) by (rewrite Z.div_div by lia; reflexivity).
  replace (u / 4096) with (u / 64 / 64) by (rewrite Z.div_div by lia; reflexivity).
  rewrite Hdd,Hdc,Hdb,Hcb,Hcc,Hcd. f_equal. lia.
Qed.


Local Lemma trailing c : between 128 191 c = true -> 128 <= c <= 191.
Proof.
  unfold between. rewrite andb_true_iff, !Z.leb_le. auto.
Qed.

Local Lemma non_ascii a tail u extra :
  128 <= a -> read8 a tail = Take [u] extra ->
  usable u /\ fs_char u = a :: firstn extra tail.
Proof.
  intros Ha H. unfold read8 in H. rewrite (proj2 (Z.ltb_ge a 128) Ha) in H.
  destruct ((a <? 194) || (244 <? a) || invalid_second a tail) eqn:Hbad; [discriminate|].
  apply orb_false_iff in Hbad as [Hb Hsecond].
  apply orb_false_iff in Hb as [Hmin Hmax]. apply Z.ltb_ge in Hmin. apply Z.ltb_ge in Hmax.
  destruct (a <? 224) eqn:Htwo.
  - apply Z.ltb_lt in Htwo. destruct tail as [|b tail]; [discriminate|].
    cbn [continuations] in H. destruct (between 128 191 b) eqn:Hb; [|discriminate].
    inversion H; subst. apply two; [lia|apply trailing; assumption].
  - apply Z.ltb_ge in Htwo. destruct (a <? 240) eqn:Hthree.
    + apply Z.ltb_lt in Hthree. destruct tail as [|b [|c tail]]; [discriminate| |].
      * cbn [continuations] in H. destruct (between 128 191 b); discriminate.
      * cbn [continuations] in H. destruct (between 128 191 b) eqn:Hb; [|discriminate].
        destruct (between 128 191 c) eqn:Hc; [|discriminate].
        inversion H; subst. apply three; [lia|apply trailing; assumption|apply trailing; assumption| |].
        -- intros ->. cbn [invalid_second] in Hsecond.
           destruct (Z.ltb_spec b 160); [discriminate|assumption].
        -- intros ->. cbn [invalid_second] in Hsecond.
           destruct (Z.leb_spec 160 b); [discriminate|assumption].
    + apply Z.ltb_ge in Hthree. destruct tail as [|b tail]; [discriminate|].
      cbn [continuations] in H. destruct (between 128 191 b) eqn:Hb; [|discriminate].
      destruct tail as [|c tail]; [discriminate|]. cbn [continuations] in H.
      destruct (between 128 191 c) eqn:Hc; [|discriminate].
      destruct tail as [|d tail]; [discriminate|]. cbn [continuations] in H.
      destruct (between 128 191 d) eqn:Hd; [|discriminate].
      inversion H; subst. apply four; [lia|apply trailing; assumption|apply trailing; assumption|
        apply trailing; assumption| |].
      * intros ->. cbn [invalid_second] in Hsecond.
        destruct (Z.ltb_spec b 144); [discriminate|assumption].
      * intros ->. cbn [invalid_second] in Hsecond.
        destruct (Z.leb_spec 144 b); [discriminate|assumption].
Qed.

Lemma one_correct c tail :
  octet c ->
  let '(u,extra) := one c tail in
  usable u /\ fs_char u = c :: firstn extra tail.
Proof.
  intros H. unfold octet in H. unfold one. destruct (Z.ltb_spec c 128).
  - unfold read8. rewrite (proj2 (Z.ltb_lt c 128) ltac:(lia)).
    destruct (scalar c ltac:(lia) ltac:(lia)) as [Hu ->]. split; [assumption|].
    unfold utf8_char. rewrite (proj2 (Z.ltb_lt c 128) ltac:(lia)). reflexivity.
  - assert (Hraw : raw_surrogate (56320 + c) = true).
    { unfold raw_surrogate. rewrite andb_true_iff, !Z.leb_le. lia. }
    assert (Hescape : usable (56320 + c) /\ fs_char (56320 + c) = [c]).
    { unfold usable, accepted, fs_char. rewrite Hraw, orb_true_r.
      split; [split; [lia|reflexivity]|]. f_equal. lia. }
    destruct (read8 c tail) as [| |[|u [|v rest]] extra] eqn:Hr;
      try exact Hescape. apply non_ascii; assumption.
Qed.


Lemma decode_n_correct n bytes :
  (length bytes <= n)%nat -> Forall octet bytes ->
  Forall usable (decode_n n bytes) /\ flat_map fs_char (decode_n n bytes) = bytes.
Proof.
  revert bytes. induction n as [|n IH]; intros [|c tail] Hlen Hbytes;
    simpl in Hlen; try lia; try (split; [apply Forall_nil|reflexivity]).
  inversion Hbytes as [|? ? Hc Htail]; subst. pose proof (one_correct c tail Hc) as Hstep.
  cbn [decode_n]. destruct (one c tail) as [u k]. destruct Hstep as [Hu Hs].
  assert (Hrest : Forall octet (skipn k tail)).
  { rewrite <- (firstn_skipn k tail) in Htail. now apply Forall_app in Htail as [_ Htail]. }
  destruct (IH (skipn k tail) ltac:(rewrite length_skipn; simpl in Hlen; lia) Hrest) as [Hok Heq].
  split; [constructor; assumption|]. cbn [flat_map]. rewrite Hs, Heq. simpl.
  now rewrite firstn_skipn.
Qed.

Lemma accepted_input s : Forall usable s -> invalid s = None.
Proof.
  induction 1 as [|c tail [_ Hc] _ IH]; [reflexivity|].
  simpl. now rewrite Hc,IH.
Qed.

Theorem roundtrip bytes :
  Forall octet bytes ->
  Forall usable (decode bytes) /\ invalid (decode bytes) = None /\
  flat_map fs_char (decode bytes) = bytes.
Proof.
  intros Hbytes. unfold decode.
  destruct (decode_n_correct (length bytes) bytes (le_n _) Hbytes) as [Hvalid Heq].
  split; [assumption|]. split; [now apply accepted_input|assumption].
Qed.

Lemma first_invalid data i :
  invalid data = Some i ->
  exists before c rest, data = before ++ c :: rest /\ length before = i /\
    invalid before = None /\ accepted c = false.
Proof.
  revert i. induction data as [|c data IH]; intros i H; [discriminate|].
  simpl in H. destruct (accepted c) eqn:Hc.
  - destruct (invalid data) as [j|] eqn:Hd; [|discriminate]. injection H as <-.
    destruct (IH j eq_refl) as [before [bad [rest [-> [Hlen [Hok Hbad]]]]]].
    exists (c :: before), bad, rest. simpl. rewrite Hc,Hok,Hlen. auto.
  - injection H as <-. exists [], c, data. auto.
Qed.

Example invalid_scalar :
  decode [237;160;128;65;240;159;144;141] = [56557;56480;56448;65;128013].
Proof. reflexivity. Qed.
Example short_sequence : decode [226;130] = [56546;56450].
Proof. reflexivity. Qed.
Example invalid_position : invalid [65;56448;55296;122] = Some 2%nat.
Proof. reflexivity. Qed.


Lemma decoded_length bytes : (length (decode bytes) <= length bytes)%nat.
Proof.
  unfold decode. generalize (length bytes) as n. intros n. revert bytes.
  induction n as [|n IH]; intros [|c rest]; try (simpl; lia).
  cbn [decode_n]. destruct (one _ _) as [u k]. simpl. apply le_n_S. apply IH.
Qed.
