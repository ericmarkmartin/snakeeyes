From Stdlib Require Import String List Bool ZArith Lia.
From SnakeEyes.Runtime Require Import Text Metadata StatefulDecode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(* Common profile of printf and PyUnicode_FromFormat. Exactly one
   narrow string, optional decimal byte precision, ASCII literals
   and any number of escaped percent signs. *)
Record template := Template {
  prefix : text;
  precision : option Z;
  suffix : text
}.

Fixpoint literals (bytes acc : text) : option (text * option text) :=
  match bytes with
  | [] => Some (rev acc, None)
  | 37 :: 37 :: rest => literals rest (37 :: acc)
  | 37 :: rest => Some (rev acc, Some rest)
  | c :: rest => if between 1 127 c then literals rest (c :: acc) else None
  end.

Definition finish pre limit tail :=
  match literals tail [] with
  | Some (post, None) => Some (Template pre limit post)
  | _ => None
  end.

Fixpoint decimal pre n (bytes : text) :=
  match bytes with
  | [] => None
  | 115 :: rest => finish pre (Some n) rest
  | c :: rest =>
      let next := 10 * n + c - 48 in
      if between 48 57 c && (next <=? 2147483647)
      then decimal pre next rest else None
  end.

Definition parse fmt :=
  match literals fmt [] with
  | Some (pre, Some (115 :: rest)) => finish pre None rest
  | Some (pre, Some (46 :: c :: rest)) =>
      if between 48 57 c then decimal pre (c - 48) rest else None
  | _ => None
  end.

Definition clipped pat (arg : text) :=
  match precision pat with
  | Some n => if n <? Z.of_nat (length arg) then firstn (Z.to_nat n) arg else arg
  | None => arg
  end.

Definition expand convert pat (arg : text) : text :=
  prefix pat ++ convert (clipped pat arg) ++ suffix pat.

Definition bytes := expand (fun s => s).

(* The nonincremental "replace" handler consumes the longest initial
   segment that can start a valid UTF-8 code point. In particular an
   ED A0..BF prefix is already invalid at the second byte. *)
Definition extra_invalid a (tail : text) : nat :=
  match tail with
  | [] => 0
  | b :: rest =>
      if between 224 244 a && between 128 191 b &&
         negb (invalid_second a [b; 0]) then
        match rest with
        | c :: _ => if (240 <=? a) && between 128 191 c then 2 else 1
        | [] => 1
        end
      else 0
  end.

Fixpoint replace_n (fuel : nat) (input : text) : text :=
  match fuel, input with
  | S n, a :: rest =>
      match read8 a rest with
      | Take chars extra => chars ++ replace_n n (skipn extra rest)
      | _ => 65533 :: replace_n n (skipn (extra_invalid a rest) rest)
      end
  | _, _ => []
  end.

Definition replace_utf8 s := replace_n (length s) s.
Definition unicode := expand replace_utf8.

Definition plain := Template [] None [].
Lemma parse_plain : parse (ascii "%s") = Some plain.
Proof. reflexivity. Qed.
Lemma plain_bytes arg : bytes plain arg = arg.
Proof. unfold bytes, expand. simpl. apply app_nil_r. Qed.
Lemma plain_unicode arg : unicode plain arg = replace_utf8 arg.
Proof. unfold unicode, expand. simpl. apply app_nil_r. Qed.

Lemma clipped_bound pat arg :
  (length (clipped pat arg) <= length arg)%nat.
Proof.
  unfold clipped. destruct (precision pat) as [n|]; [|lia].
  destruct (n <? Z.of_nat (length arg)); [rewrite length_firstn; lia|lia].
Qed.

Lemma expand_size pat arg :
  (length (bytes pat arg) <= length (prefix pat) + length arg + length (suffix pat))%nat.
Proof.
  unfold bytes, expand. rewrite !length_app. pose proof (clipped_bound pat arg). lia.
Qed.

Example one_string :
  parse (ascii "%% %.003s %%") =
  Some (Template (ascii "% ") (Some 3) (ascii " %")).
Proof. reflexivity. Qed.
Example two_strings : parse (ascii "%s%s") = None.
Proof. reflexivity. Qed.
Example unsafe_conversion : parse (ascii "%n") = None.
Proof. reflexivity. Qed.
Example overflow_precision : parse (ascii "%.2147483648s") = None.
Proof. reflexivity. Qed.
Example split_character :
  unicode (Template [] (Some 2) []) [240;159;144;141] = [65533].
Proof. reflexivity. Qed.
Example illegal_surrogate :
  replace_utf8 [237;160;128;65] = [65533;65533;65533;65].
Proof. reflexivity. Qed.


(* Capacity counts payload bytes and excludes the terminating NUL.
   A C library failure leaves the bytes before the first NUL unknown.
   Callers can strengthen this relation using their libc model. *)
Definition bounded capacity (rendered : text) code contents :=
  (code = Z.of_nat (length rendered) /\ code <= 2147483647 /\
    contents = firstn capacity rendered) \/
  (-2147483648 <= code < 0 /\ (length contents <= capacity)%nat /\
    Forall (fun b => 0 < b <= 255) contents).

Definition shortened capacity code :=
  (code <? 0) || (Z.of_nat capacity <? code).

Lemma bounded_length capacity rendered code contents :
  bounded capacity rendered code contents -> (length contents <= capacity)%nat.
Proof.
  intros [[_ [_ ->]]|[_ [H _]]]; [rewrite length_firstn; lia|assumption].
Qed.

Lemma bounded_complete capacity rendered code contents :
  bounded capacity rendered code contents -> shortened capacity code = false ->
  contents = rendered /\ code = Z.of_nat (length rendered).
Proof.
  unfold shortened. rewrite orb_false_iff, !Z.ltb_ge.
  intros [[-> [_ ->]]|[[H Hneg] _]] [Hlo Hhi]; [|lia].
  rewrite firstn_all2 by lia. auto.
Qed.

Lemma bounded_truncated capacity rendered code contents :
  bounded capacity rendered code contents -> 0 <= code ->
  shortened capacity code = true ->
  code = Z.of_nat (length rendered) /\ contents = firstn capacity rendered /\
  length contents = capacity /\ (capacity < length rendered)%nat.
Proof.
  unfold shortened. rewrite orb_true_iff, !Z.ltb_lt.
  intros [[-> [_ ->]]|[[H Hneg] _]] Hlo Hhi; [|lia].
  rewrite length_firstn. repeat split; lia.
Qed.
