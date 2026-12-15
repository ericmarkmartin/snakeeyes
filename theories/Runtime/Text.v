From Stdlib Require Import ZArith List Bool.
From SnakeEyes.Runtime Require Import Result Indexed Slices.
Import ListNotations.
Local Open Scope Z_scope.

Definition text := list Z.
Definition codepoint (n : Z) := 0 <= n <= 1114111.
Definition valid_text (s : text) := Forall codepoint s.
Definition character_count (s : text) := Z.of_nat (length s).

Fixpoint compare_text (xs ys : text) : Z :=
  match xs, ys with
  | [], [] => 0 | [], _ => -1 | _, [] => 1
  | x :: xs, y :: ys => if x <? y then -1 else if y <? x then 1 else compare_text xs ys
  end.

(* In CPython 3.13 the wide-character ASCII comparison stops at an
   embedded U+0000 and reports the remaining Python string as longer.
   Ordinary Unicode comparison still compares every code point. *)
Fixpoint compare_wide_ascii (xs ys : text) : Z :=
  match xs, ys with
  | [], [] => 0 | [], _ => -1 | _, [] => 1
  | x :: xs, y :: ys => if x =? 0 then 1 else if x <? y then -1 else if y <? x then 1
                       else compare_wide_ascii xs ys
  end.

Definition compare_ascii (s bytes : text) :=
  if existsb (fun n => 255 <? n) s then compare_wide_ascii s bytes else compare_text s bytes.

Definition same_text (xs ys : text) := if list_eq_dec Z.eq_dec xs ys then 1 else 0.

(* UTF-8 never represents an isolated surrogate, even though a Python
   Unicode object may contain one. *)
Definition continuation n := 128 + n mod 64.
Definition utf8_char n :=
  if n <? 128 then [n] else if n <? 2048 then [192 + n / 64; continuation n]
  else if n <? 65536 then [224 + n / 4096; continuation (n / 64); continuation n]
  else [240 + n / 262144; continuation (n / 4096); continuation (n / 64); continuation n].
Definition surrogate n := (55296 <=? n) && (n <=? 57343).
Definition equal_utf8 (s bytes : list Z) :=
  if existsb surrogate s then 0 else same_text (flat_map utf8_char s) bytes.

(* Do not clip a positive start past the end. Even an empty needle must
   fail in that case. Include the final boundary as an empty match. *)
Definition adjust_bound n i := if i <? 0 then Z.max 0 (n + i) else i.
Definition match_at (s sub : text) i :=
  if list_eq_dec Z.eq_dec (segment s i (i + character_count sub)) sub then true else false.
Definition matches (s sub : text) start stop :=
  let n := character_count s in
  let lo := adjust_bound n start in
  let hi := Z.min n (adjust_bound n stop) - character_count sub in
  filter (match_at s sub) (map (fun k => lo + Z.of_nat k) (seq 0 (Z.to_nat (hi - lo + 1)))).

Fixpoint nonoverlap (positions : list Z) width next : Z :=
  match positions with
  | [] => 0
  | i :: rest => if i <? next then nonoverlap rest width next
                 else 1 + nonoverlap rest width (i + width)
  end.

Inductive query := Find (direction : Z) | Tail (direction : Z) | Count.
Definition search q s sub start stop :=
  let hits := matches s sub start stop in
  match q with
  | Find direction => hd (-1) (if 0 <? direction then hits else rev hits)
  | Tail direction =>
      let n := character_count s in
      let pos := if 0 <? direction then Z.min n (adjust_bound n stop) - character_count sub
                 else adjust_bound n start in
      if in_dec Z.eq_dec pos hits then 1 else 0
  | Count => nonoverlap hits (character_count sub) 0
  end.
Definition contains_text s sub :=
  match matches s sub 0 (character_count s) with [] => 0 | _ => 1 end.

Example empty_past_end : search (Find 1) [97] [] 2 9 = -1.
Proof. reflexivity. Qed.
Example overlapping : search Count [97;97;97] [97;97] 0 3 = 1.
Proof. reflexivity. Qed.
Example utf8_non_bmp : equal_utf8 [128013] [240;159;144;141] = 1.
Proof. reflexivity. Qed.
Example utf8_surrogate : equal_utf8 [55296] [237;160;128] = 0.
Proof. reflexivity. Qed.

Inductive text_error := BadOrdinal | StringIndex | Allocation.
Record text_model (W O E : Type) := {
  payload : W -> O -> option text;
  exact_string : W -> O -> bool;
  (* A handler can replace an unencodable surrogate and the result may
     survive a later change to that handler. Ordinary scalar text still
     has a unique UTF-8 representation. *)
  utf8_cache : W -> O -> option text;
  utf8_cache_plain : forall w x s bytes, payload w x = Some s ->
    utf8_cache w x = Some bytes -> existsb surrogate s = false ->
    bytes = flat_map utf8_char s;
  make_text : text -> W -> api_result O E -> W -> Prop;
  fail_text : text_error -> W -> E -> W -> Prop;
  xid_start : Z -> bool;
  xid_continue : Z -> bool
}.
Arguments payload {W O E} _.
Arguments exact_string {W O E} _.
Arguments utf8_cache {W O E} _.
Arguments utf8_cache_plain {W O E} _.
Arguments make_text {W O E} _.
Arguments fail_text {W O E} _.
Arguments xid_start {W O E} _.
Arguments xid_continue {W O E} _.

Section Text.
  Context {W O E : Type}.
  Variable model : text_model W O E.

  Definition string_view w x s := payload model w x = Some s /\ valid_text s.
  Definition equal_utf8_at w x s bytes :=
    match utf8_cache model w x with
    | Some saved => same_text saved bytes
    | None => equal_utf8 s bytes
    end.

  Lemma equal_utf8_plain w x s bytes :
    string_view w x s -> existsb surrogate s = false ->
    equal_utf8_at w x s bytes = equal_utf8 s bytes.
  Proof.
    intros [Hs _] Hplain. unfold equal_utf8_at.
    destruct (utf8_cache model w x) as [saved|] eqn:Hcache; [|reflexivity].
    rewrite (utf8_cache_plain model w x s saved Hs Hcache Hplain).
    unfold equal_utf8. rewrite Hplain. reflexivity.
  Qed.

  Definition identifier s :=
    match s with
    | [] => false
    | c :: rest => ((c =? 95) || xid_start model c) && forallb (xid_continue model) rest
    end.

  Definition build s w out after :=
    make_text model s w out after /\
    match out with Returned obj => string_view after obj s | Raised _ => True end.
  Definition failed {A} why w (out : api_result A E) after :=
    exists e, out = Raised e /\ fail_text model why w e after.

  Definition ordinal n w out after :=
    if (0 <=? n) && (n <=? 1114111) then build [n] w out after else failed BadOrdinal w out after.
  Definition read_char s i w (out : api_result Z E) after :=
    match at_index s i with
    | Some c => out = Returned c /\ after = w
    | None => failed StringIndex w out after
    end.
  Definition from_object x s w out after :=
    if exact_string model w x then out = Returned x /\ after = w
    else build s w out after /\ match out with Returned y => exact_string model after y = true | _ => True end.
  Definition substring x s i j w out after :=
    if (i <? 0) || (j <? 0) then failed StringIndex w out after
    else if (i =? 0) && (character_count s <=? j) then from_object x s w out after
    else build (segment s i j) w out after.

  (* Matching mixed-width substrings can require a temporary buffer. *)
  Definition answer may_allocate result w (out : api_result Z E) after :=
    (out = Returned result /\ after = w) \/
    (may_allocate = true /\ failed Allocation w out after).
End Text.

Definition search_error q := match q with Find _ => -2 | _ => -1 end.
Definition allocates q := match q with Tail _ => false | _ => true end.
