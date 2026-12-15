From Stdlib Require Import List ZArith Bool Lia.
From SnakeEyes.Runtime Require Import Result Text Codecs CodecRegistry.
Require SnakeEyes.Runtime.StatefulDecode.
Import ListNotations.
Local Open Scope Z_scope.

Inductive representation := Compact | Dictionary.
Inductive entry := Missing | Ordinal (n : Z) | Characters (s : text) | ByteString (s : text) | Invalid.
Inductive policy := Reject | Ignore | Replace | Custom.
Inductive prediction := Complete (s : text) | Failed | Delegated.

(* Only the first 256 positions participate. The compact representation
   reserves zero for NUL and 255 as a missing block number. *)
Definition map_shape (s : text) :=
  match firstn 256 s with
  | 0 :: tail =>
      let ordinary := filter (fun c => negb (c =? 65534)) tail in
      let blocks := nodup Z.eq_dec (map (fun c => c / 128) ordinary) in
      if forallb (fun c => (0 <? c) && (c <=? 65535)) tail && Nat.ltb (length blocks) 255
      then Compact else Dictionary
  | _ => Dictionary
  end.

Fixpoint last_index (c : Z) (s : text) : option nat :=
  match s with
  | [] => None
  | x :: tail =>
      match last_index c tail with
      | Some i => Some (S i)
      | None => if c =? x then Some 0%nat else None
      end
  end.

Definition inverse (s : text) (c : Z) :=
  if (c =? 65534) && match map_shape s with Compact => true | Dictionary => false end
  then Missing else
    match last_index c (firstn 256 s) with
    | Some i => Ordinal (Z.of_nat i)
    | None => Missing
    end.

Lemma last_index_absent c s : ~ In c s -> last_index c s = None.
Proof.
  induction s as [|x tail IH]; [reflexivity|]. simpl. intros H.
  rewrite IH by tauto. assert (c <> x) by intuition. apply Z.eqb_neq in H0. rewrite H0. reflexivity.
Qed.

Lemma last_index_visible c prefix suffix :
  ~ In c suffix -> last_index c (prefix ++ c :: suffix) = Some (length prefix).
Proof.
  intros H. induction prefix; simpl.
  - rewrite (last_index_absent _ _ H), Z.eqb_refl. reflexivity.
  - rewrite IHprefix. reflexivity.
Qed.

Lemma inverse_visible c prefix suffix :
  c <> 65534 -> ~ In c suffix -> (length (prefix ++ c :: suffix) <= 256)%nat ->
  inverse (prefix ++ c :: suffix) c = Ordinal (Z.of_nat (length prefix)).
Proof.
  intros Hc Hlast Hlen. unfold inverse. rewrite firstn_all2 by assumption.
  rewrite (last_index_visible _ _ _ Hlast).
  apply Z.eqb_neq in Hc. rewrite Hc. reflexivity.
Qed.

Definition unmapped policy :=
  match policy with
  | Reject => Failed | Ignore => Complete [] | Replace => Complete [65533] | Custom => Delegated
  end.

Definition decode_entry policy item :=
  match item with
  | Missing | Ordinal 65534 | Characters [65534] => unmapped policy
  | Ordinal n => if (0 <=? n) && (n <=? 1114111) then Complete [n] else Failed
  | Characters s => Complete s
  | _ => Failed
  end.
Definition encode_entry item :=
  match item with
  | Ordinal n => if (0 <=? n) && (n <=? 255) then Complete [n] else Failed
  | ByteString data => Complete data
  | _ => Failed
  end.

(* An empty string can delete an entry. A dynamic handler may alter the
   entire remaining input, so stop predicting at its first invocation. *)
Fixpoint mapped (lookup : Z -> prediction) (s : text) : prediction :=
  match s with
  | [] => Complete []
  | c :: tail =>
      match lookup c with
      | Complete prefix =>
          match mapped lookup tail with
          | Complete rest => Complete (prefix ++ rest)
          | other => other
          end
      | other => other
      end
  end.

Definition table_entry s n :=
  match nth_error s (Z.to_nat n) with Some c => Ordinal c | None => Missing end.
Definition predicted expected value :=
  match expected with Complete data => value = data | Failed => False | Delegated => True end.

Example duplicate_uses_last : inverse [0;97;97] 97 = Ordinal 2.
Proof. reflexivity. Qed.
Example compact_omits_sentinel : inverse [0;65534] 65534 = Missing.
Proof. reflexivity. Qed.
Example dictionary_retains_sentinel : inverse [65;65534] 65534 = Ordinal 1.
Proof. reflexivity. Qed.
Example multi_code_point : decode_entry Reject (Characters [65534;65]) = Complete [65534;65].
Proof. reflexivity. Qed.

Definition default_name : text := [117;116;102;45;56].
Definition codec_name name := match name with Some s => s | None => default_name end.
Inductive target := AnyObject | UnicodeOnly.
Inductive adapter := FromBuffer | Legacy (dir : direction) (result : target).
Inductive bad_input := BadTable | BadText | NoMapping | NotBytes | NotUnicode.

Record charmap_model (W O E : Type) := {
  codecs : codec_model W O E;
  registry : registry_model W O E;
  shape : W -> O -> representation;
  (* Some certifies stable answers for this operation. A compact reverse
     map supports encoding lookups but has no Python item protocol. *)
  encode_table : W -> O -> option (Z -> entry);
  decode_table : W -> O -> option (Z -> entry);
  handling : W -> option text -> policy;
  make_map : text -> W -> api_result O E -> W -> Prop;
  encode_effect : O -> O -> W -> api_result O E -> W -> Prop;
  decode_effect : O -> option text -> text -> W -> api_result O E -> W -> Prop;
  fail : bad_input -> W -> E -> W -> Prop;

  warn : direction -> target -> W -> api_result unit E -> W -> Prop;
  canonicalize : O -> W -> O -> W -> Prop;
  acquire : O -> W -> api_result text E -> W -> Prop;
  replace_buffer_error : E -> W -> E -> W -> Prop;
  release_buffer : O -> option E -> W -> W -> Prop;
  check_empty : option text -> option text -> W -> api_result O E -> W -> Prop
}.
Arguments codecs {W O E} _.
Arguments registry {W O E} _.
Arguments shape {W O E} _.
Arguments encode_table {W O E} _.
Arguments decode_table {W O E} _.
Arguments handling {W O E} _.
Arguments make_map {W O E} _.
Arguments encode_effect {W O E} _.
Arguments decode_effect {W O E} _.
Arguments fail {W O E} _.
Arguments warn {W O E} _.
Arguments canonicalize {W O E} _.
Arguments acquire {W O E} _.
Arguments replace_buffer_error {W O E} _.
Arguments release_buffer {W O E} _.
Arguments check_empty {W O E} _.

Section Maps.
  Context {W O E : Type}.
  Variable model : charmap_model W O E.
  Let cm := codecs model.
  Let tm := strings cm.

  Definition invalid why w (out : api_result O E) after :=
    exists e, out = Raised e /\ fail model why w e after.

  Definition build_map x w out after :=
    match payload tm w x with
    | None | Some [] => invalid BadTable w out after
    | Some s =>
        make_map model s w out after /\
        match out with
        | Returned table => shape model after table = map_shape s /\
                            encode_table model after table = Some (inverse s)
        | Raised _ => True
        end
    end.

  Definition encode_map x table w out after :=
    match payload tm w x, table with
    | None, _ => invalid BadText w out after
    | _, None => invalid NoMapping w out after
    | Some s, Some obj =>
        encode_effect model x obj w out after /\
        match out with
        | Returned result =>
            exists bytes, buffer cm Bytes after result = Some bytes /\
              match s, encode_table model w obj with
              | [], _ => bytes = []
              | _, Some lookup => mapped (fun c => encode_entry (lookup c)) s = Complete bytes
              | _, None => True
              end
        | Raised _ => True
        end
    end.

  Definition known_table w obj :=
    if exact_string tm w obj then option_map table_entry (payload tm w obj)
    else decode_table model w obj.

  Definition decode_map bytes table errors w out after :=
    match table with
    | None => Codecs.decode_effect cm Latin1 errors bytes w out after /\
        match out with Returned obj => string_view tm after obj bytes | Raised _ => True end
    | Some obj =>
        decode_effect model obj errors bytes w out after /\
        match out with
        | Returned result => exists data, string_view tm after result data /\
            match bytes, known_table w obj with
            | [], _ => data = []
            | _, Some lookup =>
                predicted (mapped (fun c => decode_entry (handling model w errors) (lookup c)) bytes) data
            | _, None => True
            end
        | Raised _ => True
        end
    end.

  Lemma build_encode x s c table w mid result after data :
    payload tm w x = Some s -> build_map x w (Returned table) mid ->
    payload tm mid c = Some data -> encode_map c (Some table) mid (Returned result) after ->
    exists bytes, buffer cm Bytes after result = Some bytes /\
      mapped (fun ch => encode_entry (inverse s ch)) data = Complete bytes.
  Proof.
    intros Hx Hbuild Hc Hencoded. unfold build_map in Hbuild. rewrite Hx in Hbuild.
    destruct s as [|a s]; [destruct Hbuild as [err [Heq _]]; discriminate|].
    destruct Hbuild as [_ [_ Htable]]. unfold encode_map in Hencoded. rewrite Hc in Hencoded.
    destruct Hencoded as [_ [bytes [Hb H]]]. exists bytes. split; [assumption|].
    rewrite Htable in H. destruct data; [subst; reflexivity|assumption].
  Qed.
End Maps.

Section Adapters.
  Context {W O E : Type}.
  Variable model : charmap_model W O E.
  Let cm := codecs model.
  Let tm := strings cm.
  Let reg := registry model.

  (* The decode-to-Unicode adapter can replace an empty or one-byte
     result by its canonical instance and release the original. *)
  Definition canonical dir s :=
    match dir, s with
    | Decode, [] => true
    | Decode, [c] => c <? 256
    | _, _ => false
    end.

  Definition check_result dir kind raw w out after :=
    match kind with
    | AnyObject => out = Returned raw /\ after = w
    | UnicodeOnly =>
        match payload tm w raw with
        | None => exists e mid, fail model NotUnicode w e mid /\ out = Raised e /\
                                  release reg raw (Some e) mid after
        | Some s => exists result, out = Returned result /\ string_view tm after result s /\
            if canonical dir s then canonicalize model raw w result after
            else result = raw /\ after = w
        end
    end.

  (* These four deprecated entry points emit a warning on valid input.
     A warning filter can raise before the codec is consulted. *)
  Definition legacy dir kind x name errors w out after :=
    match payload tm w x with
    | None => invalid model BadText w out after
    | Some _ =>
        exists warning ready, warn model dir kind w warning ready /\
        match warning with
        | Raised e => out = Raised e /\ after = ready
        | Returned _ => exists result mid,
            convert reg dir (codec_name name) x errors ready result mid /\
            match result with
            | Raised e => out = Raised e /\ after = mid
            | Returned obj => check_result dir kind obj mid out after
            end
        end
    end.

  Definition valid_default name bytes (data : text) :=
    codec_name name = default_name ->
    forall expected, StatefulDecode.parse StatefulDecode.U8 StatefulDecode.Native false bytes =
                     Some (expected, []) -> data = expected.

  Definition decode_bytes name errors bytes w out after :=
    match bytes with
    | [] =>
        check_empty model name errors w out after /\
        match out with Returned result => string_view tm after result [] | Raised _ => True end
    | _ =>
        Codecs.decode_effect cm (Named name) errors bytes w out after /\
        match out with
        | Returned result => exists data, string_view tm after result data /\ valid_default name bytes data
        | Raised _ => True
        end
    end.

  (* Buffer acquisition and release may call exporter code. An empty
     view is released before any optional validation of codec names. *)
  Definition from_exporter x name errors w out after :=
    exists acquired ready, acquire model x w acquired ready /\
      match acquired with
      | Raised e => exists err, out = Raised err /\ replace_buffer_error model e ready err after
      | Returned [] => exists mid, release_buffer model x None ready mid /\
                                  decode_bytes name errors [] mid out after
      | Returned bytes => exists mid, decode_bytes name errors bytes ready out mid /\
          release_buffer model x (indicator out) mid after /\
          match out with
          | Returned obj => forall s, string_view tm mid obj s -> string_view tm after obj s
          | Raised _ => True
          end
      end.

  Definition from_encoded x name errors w out after :=
    match buffer cm Bytes w x with
    | Some bytes => decode_bytes name errors bytes w out after
    | None =>
        match payload tm w x with
        | Some _ => invalid model NotBytes w out after
        | None => from_exporter x name errors w out after
        end
    end.

  Definition apply_adapter op :=
    match op with FromBuffer => from_encoded | Legacy dir kind => legacy dir kind end.

  Lemma default_bytes x bytes errors w result after data :
    buffer cm Bytes w x = Some bytes ->
    StatefulDecode.parse StatefulDecode.U8 StatefulDecode.Native false bytes = Some (data, []) ->
    from_encoded x (Some default_name) errors w (Returned result) after ->
    string_view tm after result data.
  Proof.
    intros Hbytes Hparse. unfold from_encoded. rewrite Hbytes.
    destruct bytes as [|c bytes].
    - injection Hparse as <-. intros [_ H]. exact H.
    - intros [_ [s [H Hview]]]. rewrite <- (Hview eq_refl _ Hparse). exact H.
  Qed.

  Lemma legacy_unicode dir x name errors w result after :
    legacy dir UnicodeOnly x name errors w (Returned result) after ->
    exists data, string_view tm after result data.
  Proof.
    unfold legacy. destruct (payload tm w x); [|intros [e [H _]]; discriminate].
    intros [[[]|e] [ready [_ H]]]; [|destruct H as [Heq _]; discriminate].
    destruct H as [[obj|err] [mid [_ H]]]; [|destruct H as [Heq _]; discriminate].
    unfold check_result in H. destruct (payload tm mid obj) as [s|].
    - destruct H as [y [Heq [Hv _]]]. injection Heq as ->. eauto.
    - destruct H as [e [failed [_ [Heq _]]]]. discriminate.
  Qed.
End Adapters.
