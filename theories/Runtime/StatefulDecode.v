From Stdlib Require Import List ZArith Bool Lia.
From SnakeEyes.Runtime Require Import Result Text.
Import ListNotations.
Local Open Scope Z_scope.

Inductive encoding := U7 | U8 | U16 | U32.
Inductive byte_order := Native | Little | Big.

(* Native on this target is little endian. With no mark, the order
   slot stays zero. An explicit byte order retains a leading mark. *)
Definition detect enc (bytes : text) :=
  match enc, bytes with
  | U16, 255 :: 254 :: _ | U32, 255 :: 254 :: 0 :: 0 :: _ => Little
  | U16, 254 :: 255 :: _ | U32, 0 :: 0 :: 254 :: 255 :: _ => Big
  | _, _ => Native
  end.
Definition effective enc order bytes :=
  match order with Native => detect enc bytes | _ => order end.
Definition skip_mark enc order bytes : nat :=
  match order, detect enc bytes with
  | Native, (Little | Big) => match enc with U16 => 2 | _ => 4 end
  | _, _ => 0
  end.

(* Take consumes the current byte and 'extra' further bytes. *)
Inductive step := Malformed | NeedMore | Take (chars : text) (extra : nat).

Definition between lo hi c := (lo <=? c) && (c <=? hi).
Definition high := between 55296 56319.
Definition low := between 56320 57343.
Definition combine h l := 65536 + 1024 * (h - 55296) + (l - 56320).
Definition word16 order a b :=
  match order with Big => 256 * a + b | _ => a + 256 * b end.
Definition word32 order a b c d :=
  match order with
  | Big => 65536 * word16 order a b + word16 order c d
  | _ => word16 order a b + 65536 * word16 order c d
  end.

Definition read16 order a tail :=
  match tail with
  | [] => NeedMore
  | b :: rest =>
      let u := word16 order a b in
      if high u then
        match rest with
        | c :: d :: _ =>
            let v := word16 order c d in
            if low v then Take [combine u v] 3 else Malformed
        | _ => NeedMore
        end
      else if low u then Malformed else Take [u] 1
  end.

Definition read32 order a tail :=
  match tail with
  | b :: c :: d :: _ =>
      let u := word32 order a b c d in
      if (1114111 <? u) || surrogate u then Malformed else Take [u] 3
  | _ => NeedMore
  end.

Fixpoint continuations (n width : nat) (value : Z) (tail : text) :=
  match n, tail with
  | O, _ => Take [value] width
  | S _, [] => NeedMore
  | S n, c :: rest =>
      if between 128 191 c then continuations n width (64 * value + c - 128) rest
      else Malformed
  end.

(* CPython lets an incremental decoder defer ED A0..BF at the end of
   a chunk, although a complete three-byte surrogate is invalid. *)
Definition invalid_second a (tail : text) :=
  match tail with
  | [] => false
  | b :: rest =>
      ((a =? 224) && (b <? 160)) ||
      ((a =? 237) && (160 <=? b) && match rest with [] => false | _ => true end) ||
      ((a =? 240) && (b <? 144)) || ((a =? 244) && (144 <=? b))
  end.

Definition read8 a tail :=
  if a <? 128 then Take [a] 0 else
  if (a <? 194) || (244 <? a) || invalid_second a tail then Malformed else
  if a <? 224 then continuations 1 1 (a - 192) tail else
  if a <? 240 then continuations 2 2 (a - 224) tail else
  continuations 3 3 (a - 240) tail.

Definition base64 c :=
  if between 65 90 c then Some (c - 65) else
  if between 97 122 c then Some (c - 97 + 26) else
  if between 48 57 c then Some (c - 48 + 52) else
  if c =? 43 then Some 62 else if c =? 47 then Some 63 else None.

Definition flush (pending : option Z) front :=
  match pending with Some h => h :: front | None => front end.

Definition write_unit u pending front :=
  let plain := if high u then (Some u, flush pending front)
               else (None, u :: flush pending front) in
  match pending with
  | Some h => if low u then (None, combine h u :: front) else plain
  | None => plain
  end.

(* An unterminated base-64 section rolls back all the way to its plus
   sign in incremental mode, even when some characters were complete. *)
Fixpoint shift7 (partial : bool) (read : nat) bits value pending front (bytes : text) :=
  let padded := (bits <? 6) && (value =? 0) in
  match bytes with
  | [] => if partial then NeedMore else
            if padded && match pending with None => true | Some _ => false end
            then Take (rev front) read else Malformed
  | c :: tail =>
      match base64 c with
      | None =>
          if padded && (c <? 128) then
            Take (rev (flush pending front)) (if c =? 45 then S read else read)
          else Malformed
      | Some digit =>
          let acc := value * 64 + digit in
          let total := bits + 6 in
          if total <? 16 then shift7 partial (S read) total acc pending front tail
          else let rem := total - 16 in
               let '(next, written) := write_unit (acc / 2 ^ rem) pending front in
               shift7 partial (S read) rem (acc mod 2 ^ rem) next written tail
      end
  end.

Definition read7 (partial : bool) a (tail : text) :=
  if a =? 43 then
    match tail with
    | 45 :: _ => Take [43] 1
    | [] => if partial then NeedMore else Take [] 0
    | b :: _ => match base64 b with
                | Some _ => shift7 partial 0 0 0 None [] tail
                | None => Malformed
                end
    end
  else if a <? 128 then Take [a] 0 else Malformed.

Definition read_next enc order partial :=
  match enc with
  | U7 => read7 partial | U8 => read8 | U16 => read16 order | U32 => read32 order
  end.

Fixpoint scan (fuel : nat) enc order partial (bytes : text) : option (text * text) :=
  match bytes with
  | [] => Some ([], [])
  | c :: tail =>
      match fuel with
      | O => None
      | S rest =>
          match read_next enc order partial c tail with
          | Malformed => None
          | NeedMore => if partial then Some ([], bytes) else None
          | Take chars extra =>
              match scan rest enc order partial (skipn extra tail) with
              | Some (data, remaining) => Some (chars ++ data, remaining)
              | None => None
              end
          end
      end
  end.

Definition parse enc order partial bytes :=
  let input := skipn (skip_mark enc order bytes) bytes in
  scan (length input) enc (effective enc order bytes) partial input.

Example partial_utf8 : parse U8 Native true [65;240;159] = Some ([65], [240;159]).
Proof. reflexivity. Qed.
Example full_utf8 : parse U8 Native false [65;240;159] = None.
Proof. reflexivity. Qed.
Example partial_pair : parse U16 Native true [254;255;216;61;220] = Some ([], [216;61;220]).
Proof. reflexivity. Qed.
Example big_pair : parse U16 Native false [254;255;216;61;220;13] = Some ([128013], []).
Proof. reflexivity. Qed.
Example explicit_mark : parse U32 Big false [0;0;254;255] = Some ([65279], []).
Proof. reflexivity. Qed.
Example shifted_tail : parse U7 Native true [65;43;65;79;107] = Some ([65], [43;65;79;107]).
Proof. reflexivity. Qed.
Example shifted_e : parse U7 Native false [65;43;65;79;107] = Some ([65;233], []).
Proof. reflexivity. Qed.

Lemma scan_suffix fuel enc order partial bytes data rest :
  scan fuel enc order partial bytes = Some (data, rest) ->
  exists prefix, bytes = prefix ++ rest /\ (partial = false -> rest = []).
Proof.
  revert bytes data rest. induction fuel as [|n IH]; intros [|c tail] data rest H.
  1,3: injection H as <- <-; exists []; auto.
  1: discriminate.
  simpl in H. destruct (read_next enc order partial c tail) as [| |chars extra]; [discriminate| |].
  - destruct partial; [|discriminate]. injection H as <- <-. exists []. split; [reflexivity|discriminate].
  - destruct (scan n enc order partial (skipn extra tail)) as [[more rem]|] eqn:Hscan;
      [|discriminate].
    injection H as <- <-. destruct (IH _ _ _ Hscan) as [prefix [Hsuffix Hfinal]].
    exists (c :: firstn extra tail ++ prefix). split; [|assumption].
    simpl. rewrite <- app_assoc, <- Hsuffix, firstn_skipn. reflexivity.
Qed.

Lemma parse_suffix enc order partial bytes data rest :
  parse enc order partial bytes = Some (data, rest) ->
  exists prefix, bytes = prefix ++ rest /\ (partial = false -> rest = []).
Proof.
  unfold parse. intros H. apply scan_suffix in H. destruct H as [prefix [Heq Hfinal]].
  exists (firstn (skip_mark enc order bytes) bytes ++ prefix). split; [|assumption].
  rewrite <- app_assoc, <- Heq, firstn_skipn. reflexivity.
Qed.

Record request := Request {
  input : text;
  errors : option text;
  initial : option byte_order;
  counted : bool
}.
Definition start_order req := match initial req with Some order => order | None => Native end.
Definition order_after enc req := option_map (fun bo => effective enc bo (input req)) (initial req).
Definition parsed enc req := parse enc (start_order req) (counted req) (input req).
Definition consumed req rest :=
  if counted req then Some (character_count (input req) - character_count rest) else None.

Lemma consumed_prefix enc req data rest n :
  parsed enc req = Some (data, rest) -> consumed req rest = Some n ->
  exists prefix, input req = prefix ++ rest /\ n = character_count prefix.
Proof.
  unfold parsed, consumed. intros H Hn. destruct (counted req); [|discriminate].
  injection Hn as <-. apply parse_suffix in H. destruct H as [prefix [Heq _]].
  exists prefix. split; [assumption|].
  unfold character_count. rewrite Heq, length_app. lia.
Qed.

Record decoder_model (W O E : Type) := {
  strings : text_model W O E;
  (* This evidence concerns the actual error handler. Even "strict"
     can be rebound by PyCodec_RegisterError. *)
  strict : W -> encoding -> request -> Prop;
  decode_effect : encoding -> request -> W -> api_result O E -> option Z -> W -> Prop
}.
Arguments strings {W O E} _.
Arguments strict {W O E} _.
Arguments decode_effect {W O E} _.

Section Decode.
  Context {W O E : Type}.
  Variable model : decoder_model W O E.

  (* None means no store to the consumed slot. A failure finishing the
     Unicode writer may happen after the store. A custom handler can
     replace the input on the exception and change its length. *)
  Definition decode enc req w out written after :=
    decode_effect model enc req w out written after /\
    (match written with Some n => counted req = true /\ 0 <= n | None => True end) /\
    match out with
    | Returned obj =>
        (counted req = true -> exists n, written = Some n) /\
        exists data, string_view (strings model) after obj data /\
          match parsed enc req with
          | Some (expected, rest) => data = expected /\ written = consumed req rest
          | None => ~ strict model w enc req
          end
    | Raised _ =>
        match parsed enc req with
        | Some (_, rest) => written = None \/ written = consumed req rest
        | None => strict model w enc req -> written = None
        end
    end.

  Lemma decode_valid enc req data rest w obj written after :
    parsed enc req = Some (data, rest) ->
    decode enc req w (Returned obj) written after ->
    string_view (strings model) after obj data /\ written = consumed req rest.
  Proof.
    intros Hparse [_ [_ [_ [s [Hview Hresult]]]]].
    rewrite Hparse in Hresult. destruct Hresult as [-> ->]. auto.
  Qed.

  Lemma decode_invalid enc req w out written after :
    strict model w enc req -> parsed enc req = None ->
    decode enc req w out written after -> exists e, out = Raised e /\ written = None.
  Proof.
    intros Hstrict Hparse [_ [_ H]]. destruct out as [obj|e].
    - destruct H as [_ [s [_ Hbad]]]. rewrite Hparse in Hbad. contradiction.
    - rewrite Hparse in H. eauto.
  Qed.

  Lemma strict_count enc req w out n after :
    strict model w enc req -> decode enc req w out (Some n) after ->
    0 <= n <= character_count (input req).
  Proof.
    intros Hstrict [_ [[Hcount Hn] H]].
    destruct (parsed enc req) as [[data rest]|] eqn:Hp.
    - assert (Heq : consumed req rest = Some n).
      { destruct out; [destruct H as [_ [s [_ [_ H]]]]|destruct H; [discriminate|]]; congruence. }
      destruct (consumed_prefix _ _ _ _ _ Hp Heq) as [prefix [Heq' ->]].
      unfold character_count. rewrite Heq', length_app. lia.
    - destruct out; [destruct H as [_ [s [_ H]]]; contradiction|].
      specialize (H Hstrict). discriminate.
  Qed.
End Decode.
