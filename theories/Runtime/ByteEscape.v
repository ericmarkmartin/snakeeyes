From Stdlib Require Import List ZArith Bool.
From SnakeEyes.Runtime Require Import Result Text Codecs.
Import ListNotations.
Local Open Scope Z_scope.

Inductive policy := Strict | Ignore | Replace | Unknown.
Inductive warning := UnknownEscape (byte : Z) | OversizedOctal (value : Z).
Inductive problem := TrailingSlash | InvalidHex | UnknownHandler | Allocation.
Inductive parsed := Parsed (data : text) (notice : option warning) | Invalid (why : problem).

Definition handling (errors : option text) :=
  match errors with
  | None => Strict
  | Some s =>
      if list_eq_dec Z.eq_dec s [115;116;114;105;99;116] then Strict else
      if list_eq_dec Z.eq_dec s [105;103;110;111;114;101] then Ignore else
      if list_eq_dec Z.eq_dec s [114;101;112;108;97;99;101] then Replace else Unknown
  end.

Definition digit c :=
  if (48 <=? c) && (c <=? 57) then c - 48 else
  if (65 <=? c) && (c <=? 70) then c - 55 else
  if (97 <=? c) && (c <=? 102) then c - 87 else 16.

Definition simple c :=
  match c with
  | 10 => Some []
  | 34 | 39 | 92 => Some [c]
  | 97 => Some [7]
  | 98 => Some [8]
  | 102 => Some [12]
  | 110 => Some [10]
  | 114 => Some [13]
  | 116 => Some [9]
  | 118 => Some [11]
  | _ => None
  end.

(* Any later syntax error wins over a pending warning. Only the first
   invalid escape triggers a warning, and only after a successful parse. *)
Definition emit prefix alert rest :=
  match rest with
  | Invalid why => Invalid why
  | Parsed suffix next =>
      Parsed (prefix ++ suffix) (match alert with None => next | Some _ => alert end)
  end.

Definition malformed mode rest :=
  match mode with
  | Strict => Invalid InvalidHex
  | Ignore => rest
  | Replace => emit [63] None rest
  | Unknown => Invalid UnknownHandler
  end.

Definition octal n rest :=
  emit [n mod 256] (if 255 <? n then Some (OversizedOctal n) else None) rest.

Fixpoint unescape mode (input : text) : parsed :=
  match input with
  | [] => Parsed [] None
  | c :: rest =>
      if c =? 92 then
        match rest with
        | [] => Invalid TrailingSlash
        | code :: tail =>
            if code =? 120 then
              (* A malformed hex escape consumes at most one hex digit. *)
              match tail with
              | a :: more =>
                  if digit a <? 16 then
                    match more with
                    | b :: suffix =>
                        if digit b <? 16 then
                          emit [16 * digit a + digit b] None (unescape mode suffix)
                        else malformed mode (unescape mode more)
                    | [] => malformed mode (Parsed [] None)
                    end
                  else malformed mode (unescape mode tail)
              | [] => malformed mode (Parsed [] None)
              end
            else if digit code <? 8 then
              let first := digit code in
              match tail with
              | a :: more =>
                  if digit a <? 8 then
                    let pair := 8 * first + digit a in
                    match more with
                    | b :: suffix =>
                        if digit b <? 8 then octal (8 * pair + digit b) (unescape mode suffix)
                        else octal pair (unescape mode more)
                    | [] => octal pair (Parsed [] None)
                    end
                  else octal first (unescape mode tail)
              | [] => octal first (Parsed [] None)
              end
            else
              match simple code with
              | Some fragment => emit fragment None (unescape mode tail)
              | None => emit [92;code] (Some (UnknownEscape code)) (unescape mode tail)
              end
        end
      else emit [c] None (unescape mode rest)
  end.

Lemma unescaped mode s :
  ~ In 92 s -> unescape mode s = Parsed s None.
Proof.
  induction s as [|c s IH]; [reflexivity|]. intros H. simpl in H.
  assert (Hc : (c =? 92) = false) by (apply Z.eqb_neq; tauto).
  cbn [unescape]. rewrite Hc, IH by tauto. reflexivity.
Qed.

Example first_warning :
  unescape Strict [92;52;48;48;92;113] = Parsed [0;92;113] (Some (OversizedOctal 256)).
Proof. reflexivity. Qed.
Example syntax_beats_warning :
  unescape Strict [92;113;92;120] = Invalid InvalidHex.
Proof. reflexivity. Qed.
Example skip_one_digit :
  unescape Replace [92;120;65;122;92;110] = Parsed [63;122;10] None.
Proof. reflexivity. Qed.

Record escape_model (W O E : Type) := {
  codecs : codec_model W O E;
  fail : problem -> W -> E -> W -> Prop;
  warn : warning -> W -> api_result unit E -> W -> Prop;
  release : O -> E -> W -> W -> Prop
}.
Arguments codecs {W O E} _.
Arguments fail {W O E} _.
Arguments warn {W O E} _.
Arguments release {W O E} _.

Section Escape.
  Context {W O E : Type}.
  Variable model : escape_model W O E.
  Local Notation result := (api_result O E).

  Definition notify alert obj data w (out : result) after :=
    match alert with
    | None => out = Returned obj /\ after = w
    | Some notice => exists warned mid, warn model notice w warned mid /\
        match warned with
        | Returned _ => out = Returned obj /\ after = mid /\
                        buffer (codecs model) Bytes after obj = Some data
        | Raised e => out = Raised e /\ release model obj e mid after
        end
    end.

  Definition decode input errors w (out : result) after :=
    match unescape (handling errors) input with
    | Invalid why =>
        (* The scratch writer is allocated before checking any escapes. *)
        exists e, out = Raised e /\ (fail model why w e after \/ fail model Allocation w e after)
    | Parsed data alert =>
        exists built mid, input_call (codecs model) (CopyBytes Bytes) data w built mid /\
          match built with
          | Raised e => out = Raised e /\ after = mid
          | Returned obj => notify alert obj data mid out after
          end
    end.

  Lemma decoded input errors w obj after :
    decode input errors w (Returned obj) after ->
    exists data alert, unescape (handling errors) input = Parsed data alert /\
                       buffer (codecs model) Bytes after obj = Some data.
  Proof.
    unfold decode. destruct (unescape _ _) as [data alert|why]; [|intros [e [H _]]; discriminate].
    intros [[x|err] [mid [[_ Hb] H]]]; [|destruct H as [He _]; discriminate].
    exists data, alert. split; [reflexivity|]. destruct alert.
    - destruct H as [[[]|err] [next [_ H]]]; [|destruct H as [He _]; discriminate].
      destruct H as [He [_ Hb']]. injection He as ->. exact Hb'.
    - destruct H as [He ->]. injection He as ->. exact Hb.
  Qed.

  Lemma promoted_warning input errors data notice w obj mid e after :
    unescape (handling errors) input = Parsed data (Some notice) ->
    input_call (codecs model) (CopyBytes Bytes) data w (Returned obj) mid ->
    notify (Some notice) obj data mid (Raised e) after ->
    decode input errors w (Raised e) after /\
    exists ready, warn model notice mid (Raised e) ready /\ release model obj e ready after.
  Proof.
    intros Hparse Hbuilt Hwarn. split.
    - unfold decode. rewrite Hparse. exists (Returned obj), mid. auto.
    - destruct Hwarn as [[[]|err] [ready [Hw H]]]; [destruct H as [He _]; discriminate|].
      destruct H as [He Hr]. injection He as ->. eauto.
  Qed.
End Escape.
