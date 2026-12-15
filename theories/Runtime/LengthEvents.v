From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Length LengthConversion.

(* A small executable observer for testing exception and release order.
   Input and output indices are allowed to denote the same object. *)
Inductive observed_error := IndexFailed | LengthFailed (why : length_fault).
Inductive length_event :=
| AskedIndex (input : nat)
| Released (obj : nat) (pending : option observed_error)
| SetLengthError (why : length_fault).

Definition observe_index (answer : api_result (nat * Z) observed_error) input
    : effect (list length_event) (nat * Z) observed_error :=
  λ w out after, out = answer /\ after = w ++ [AskedIndex input].

Definition observe_release obj (pending : option observed_error) (w after : list length_event) :=
  after = w ++ [Released obj pending].

Definition observe_fault why (w : list length_event) e after :=
  e = LengthFailed why /\ after = w ++ [SetLengthError why].

Definition observe_length maximum answer input :=
  convert_length maximum (observe_index answer) observe_release observe_fault input [].

Section Events.
  Variable maximum : Z.
  Implicit Types (answer : api_result (nat * Z) observed_error) (input obj : nat).

  Definition finish_events obj n :=
    match classify_length maximum n with
    | Returned v => (Returned v, [Released obj None])
    | Raised NegativeLength =>
        (Raised (LengthFailed NegativeLength), [Released obj None; SetLengthError NegativeLength])
    | Raised LengthOverflow =>
        (Raised (LengthFailed LengthOverflow),
          [SetLengthError LengthOverflow; Released obj (Some (LengthFailed LengthOverflow))])
    end.

  Lemma finish_observed obj n w out after :
    finish_length maximum observe_release observe_fault (obj, n) w out after <->
      out = (finish_events obj n).1 /\ after = w ++ (finish_events obj n).2.
  Proof.
    rewrite /finish_length /finish_events /=.
    destruct (classify_length maximum n) as [v|[]]; simpl.
    - split; [by intros (mid & [-> ->] & ->)|intros [-> ->]; by exists w].
    - split.
      + intros (mid & -> & e & -> & -> & ->). by rewrite -app_assoc.
      + intros [-> ->]. exists (w ++ [Released obj None]). split; first done.
        exists (LengthFailed NegativeLength). repeat split. by rewrite -app_assoc.
    - split.
      + intros (mid & (e & -> & -> & ->) & ->). by rewrite -app_assoc.
      + intros [-> ->]. exists (w ++ [SetLengthError LengthOverflow]).
        split; [by exists (LengthFailed LengthOverflow)|].
        by rewrite /observe_release -app_assoc.
  Qed.

  Definition length_events answer input :=
    match answer with
    | Raised e => (Raised e, [AskedIndex input; Released input (Some e)])
    | Returned (obj, n) =>
        ((finish_events obj n).1, AskedIndex input :: Released input None :: (finish_events obj n).2)
    end.

  (* The trace is both sufficient and necessary. In particular no
     second drop can occur after an index exception. *)
  Lemma observed_exact answer input out after :
    observe_length maximum answer input out after <-> (out, after) = length_events answer input.
  Proof.
    rewrite /observe_length /convert_length /chain /extract_length /cleanup
      /observe_index /observe_release.
    split.
    - intros (out' & ready & (mid & [-> ->] & ->) & Hfinish).
      destruct answer as [[obj n]|e].
      + apply finish_observed in Hfinish as [-> ->]. done.
      + destruct Hfinish as [-> ->]. done.
    - intros He. exists answer, ([AskedIndex input] ++ [Released input (pending answer)]).
      split; first by exists [AskedIndex input].
      destruct answer as [[obj n]|e]; injection He as -> ->; last done.
      by apply finish_observed.
  Qed.
End Events.

Example index_failure_trace :
  observe_length 7%Z (Raised IndexFailed) 1 (Raised IndexFailed)
    [AskedIndex 1; Released 1 (Some IndexFailed)].
Proof. by apply observed_exact. Qed.

Example large_negative_trace :
  observe_length 7%Z (Returned (2, (-1000)%Z)) 1 (Raised (LengthFailed NegativeLength))
    [AskedIndex 1; Released 1 None; Released 2 None; SetLengthError NegativeLength].
Proof. by apply observed_exact. Qed.

Example length_overflow_trace :
  observe_length 7%Z (Returned (2, 8%Z)) 1 (Raised (LengthFailed LengthOverflow))
    [AskedIndex 1; Released 1 None; SetLengthError LengthOverflow;
     Released 2 (Some (LengthFailed LengthOverflow))].
Proof. by apply observed_exact. Qed.

Example length_alias_trace :
  exists v, length_Z v = 7%Z /\ observe_length 7%Z (Returned (1, 7%Z)) 1 (Returned v)
    [AskedIndex 1; Released 1 None; Released 1 None].
Proof.
  destruct (length_fits 7%Z 7%Z (ltac:(lia))) as (v & Hfits & Hvalue).
  exists v. split; first done. apply observed_exact.
  by rewrite /length_events /finish_events Hfits.
Qed.
