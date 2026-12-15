From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects IntegerWidths Integral IndexedInteger
  Indexed Codecs ParseArgs ParseUnits ParseSimple ParseScalars.
Local Open Scope Z_scope.

(* A two-argument example. Testing the first object sets the value that
   the second object's index method will read. An index call produces a
   fresh integer subclass. The deprecation warning is ignored here. *)
Inductive obj := Args | Setter | Reader | Temporary (value : Z) | BoolObject (b : bool).
Inductive event :=
  | SetNext (z : Z)
  | ReadNext (z : Z)
  | Report
  | Release (err : option integer_error).
Definition world := (Z * list event)%type.
Definition log (w : world) e := (w.1, w.2 ++ [e]).
Definition start : world := (11, []).
Definition changed n : world := (n,[SetNext n]).
Definition checked n := log (changed n) (ReadNext n).
Definition finished n := log (checked n) (Release None).
Definition early_error n := log (log (checked n) Report) (Release (Some OutsideRange)).
Definition late_error n := log (finished n) Report.

Definition numbers : integral_model world obj integer_error := {|
  integer_payload := λ _ x, match x with
    | Temporary n => Some n | BoolObject b => Some (if b then 1 else 0) | _ => None end;
  invoke_index := λ _ _ _ _, False;
  raise_integer := λ why w e after, e = why /\ after = log w Report;
  build_int := λ _ _ _ _, False;
  exact_integer := λ _ _, False;
  boolean := BoolObject
|}.

Definition read (x : obj) : effect world (obj * Z) integer_error :=
  λ w r after, x = Reader /\ r = Returned (Temporary w.1, w.1) /\
    after = log w (ReadNext w.1).
Definition drop (x : obj) e (w after : world) :=
  x = Temporary w.1 /\ after = log w (Release e).
Definition protocol := IndexedInteger numbers read drop.

Lemma size_result n r after :
  indexed_size protocol Reader (changed n) r after <->
  (in_field true 64 n /\ r = Returned n /\ after = finished n) \/
  (~in_field true 64 n /\ r = Raised OutsideRange /\ after = early_error n).
Proof.
  destruct r as [z|e].
  - rewrite indexed_size_returned. split.
    + intros (tmp & mid & (_ & [= -> ->] & ->) & Hfit & _ & ->). by left.
    + intros [(Hfit & [= ->] & ->)|(_ & Hbad & _)]; last discriminate.
      by exists (Temporary n), (checked n).
  - rewrite indexed_size_raised. split.
    + intros [(_ & Hbad & _)|(tmp & z & mid & ready & (_ & [= -> ->] & ->) & Hbad &
        [-> ->] & _ & ->)]; first discriminate. by right.
    + intros [(_ & Hbad & _)|(Hbad & [= ->] & ->)]; first discriminate.
      right. by exists (Temporary n), n, (checked n), (log (checked n) Report).
Qed.

Lemma long_overflows n e after :
  ~in_field true 64 n ->
  as_long protocol Reader (changed n) (Raised e) after <->
    e = OutsideRange /\ after = late_error n.
Proof.
  intros Hbad. rewrite (as_long_raised protocol Reader (changed n) e after eq_refl). split.
  - intros [(_ & H & _)|(tmp & z & mid & ready & (_ & [= -> ->] & ->) & Hz &
      [_ ->] & -> & ->)]; [discriminate|done].
  - intros [-> ->]. right. by exists (Temporary n), n, (checked n), (finished n).
Qed.

Lemma wide_overflows n e after :
  ~in_field true 64 n ->
  as_long_long protocol Reader (changed n) (Raised e) after <->
    e = OutsideRange /\ after = early_error n.
Proof.
  intros Hbad. rewrite (as_long_long_index protocol Reader (changed n) (Raised e) after eq_refl)
    size_result. split.
  - by intros [(Hfit & _)|(_ & [= ->] & ->)]; first contradiction.
  - intros [-> ->]. by right.
Qed.

Example release_order :
  let n := 2^64 in
  as_long protocol Reader (changed n) (Raised OutsideRange) (late_error n) /\
  as_long_long protocol Reader (changed n) (Raised OutsideRange) (early_error n) /\
  early_error n ≠ late_error n.
Proof.
  cbn zeta. have Hbad : ~in_field true 64 (2^64) by intros [_ H]; apply H.
  split; first by apply long_overflows.
  split; [by apply wide_overflows|discriminate].
Qed.

Definition inputs : parser world obj integer_error :=
  Parser {|
    contents := λ k _ x, match k,x with TuplePayload,Args => Some [Setter;Reader] | _,_ => None end;
    index_failure := λ _ _ _ _, False;
    release_item := λ _ _ _, False;
    commit_list := λ _ _ _ _, False
  |} (λ _ _ _ _, False).

Definition set_next n x : effect world bool integer_error :=
  λ w out after, x = Setter /\ out = Returned true /\ after = (n,w.2 ++ [SetNext n]).

Section Calls.
  Variable strings : codec_model world obj integer_error.
  Definition model n := Scalars inputs protocol (set_next n) strings (λ _ _ _ _ _, False).

  Lemma parse_pair n r after :
    parse (scalars (model n)) 2 [Predicate;SignedSize] Args start r after <->
      (in_field true 64 n /\
        r = Answer [Stored 1;Stored n] (Returned tt) /\ after = finished n) \/
      (~in_field true 64 n /\
        r = Answer [Stored 1;Refused] (Raised OutsideRange) /\ after = early_error n).
  Proof.
    change 2%nat with (length [Predicate;SignedSize]).
    rewrite (tuple_exact inputs spelling (convert (model n)) [Predicate;SignedSize] [Setter;Reader]
      Args start r after eq_refl eq_refl) truth_size.
    split.
    - intros [(e & (_ & Hbad & _) & _)|(b & mid & out & (_ & [= ->] & ->) & Hread & ->)];
        first discriminate.
      apply (size_result n out after) in Hread as [(Hfit & -> & ->)|(Hbad & -> & ->)];
        [by left|by right].
    - intros [(Hfit & -> & ->)|(Hbad & -> & ->)]; right.
      + exists true, (changed n), (Returned n). split; first done.
        split; last done. apply (size_result n). by left.
      + exists true, (changed n), (Raised OutsideRange). split; first done.
        split; last done. apply (size_result n). by right.
  Qed.
End Calls.
