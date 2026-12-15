From Stdlib Require Import List ZArith Bool Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseUnits.

(* Units such as O!, i and p do not request cleanup. A later error
   preserves earlier writes. The conversion itself may invoke callbacks. *)
Definition keep {Y E} (r : api_result Y E) : unit_result Y E :=
  match r with Returned y => Returned (y,false) | Raised e => Raised (None,e) end.

Definition prefix {Y E} y (r : answer Y E) :=
  Answer (Stored y :: outputs r) (outcome r).
Definition stopped {Y E} n e : answer Y E :=
  Answer (Refused :: repeat Unchanged n) (Raised e).
Definition omitted {Y E} n : answer Y E :=
  Answer (repeat Unchanged n) (Returned tt).

Definition single_result {Y E} (r : api_result Y E) :=
  match r with
  | Returned y => Answer [Stored y] (Returned tt)
  | Raised e => stopped 0 e
  end.

Section Units.
  Context {W O A Y E : Type}.
  Variable args : parser W O E.
  Variable spell : A -> text.
  Variable step : A -> O -> effect W Y E.

  Definition simple : unit_model W O A Y E :=
    Units args spell (fun a x w out after =>
      exists result, out = keep result /\ step a x w result after)
      (fun _ _ _ _ _ => False).

  (* A second presentation of the semantics, without any cleanup list. *)
  Fixpoint collect us xs w (r : answer Y E) after : Prop :=
    match us, xs with
    | _, [] => r = omitted (length us) /\ after = w
    | [], _::_ => False
    | a::us, x::xs => exists out mid, step a x w out mid /\
        match out with
        | Raised e => r = stopped (length us) e /\ after = mid
        | Returned y => exists tail, collect us xs mid tail after /\ r = prefix y tail
        end
    end.

  Lemma skip_reclaim us e w after :
    reclaim simple us (repeat Skipped (length us)) e w after <-> after = w.
  Proof. by induction us. Qed.

  Lemma skipped n (out : api_result unit E) :
    finish out <$> repeat (@Skipped Y) n = repeat Unchanged n.
  Proof.
    induction n as [|n IH]; first done.
    cbn [repeat]. rewrite fmap_cons IH. by destruct out.
  Qed.

  Lemma finished_cons (y : Y) steps out :
    finished (Wrote y false :: steps) out = prefix y (finished steps (out : api_result unit E)).
  Proof. by destruct out. Qed.

  Lemma collect_exact us xs w r after :
    convert_all simple us xs w r after <-> collect us xs w r after.
  Proof.
    revert xs w r. induction us as [|a us IH]; intros [|x xs] w r.
    - split.
      + intros (steps & out & mid & Hscan & Hfin & ->). by inversion Hscan; subst.
      + intros [-> ->]. exists [], (Returned tt), w. split; last done. constructor.
    - split; last done. intros (steps & out & mid & Hscan & _ & _). inversion Hscan.
    - split.
      + intros (steps & out & mid & Hscan & Hfin & ->). inversion Hscan; subst.
        rewrite /finished skipped. done.
      + intros [-> ->]. exists (repeat Skipped (length (a::us))), (Returned tt), w.
        split; first constructor. split; first done. by rewrite /finished skipped.
    - split.
      + intros (steps & out & mid & Hscan & Hfin & ->).
        inversion Hscan as [|? ? ? ? ? written e ? Hstop|? ? ? ? ? y b next trace ? ? Hstep Hscan']; subst.
        * destruct Hstop as [[z|er] [Hbad Ha]]; first discriminate. injection Hbad as -> <-.
          exists (Raised e), mid. split; first done. split.
          -- rewrite /finished fmap_cons skipped. done.
          -- by apply (proj1 (skip_reclaim us e mid after)).
        * destruct Hstep as [[z|er] [Heq Ha]]; last discriminate. injection Heq as <- ->.
          exists (Returned y), next. split; first done.
          exists (finished trace out). split; last by apply finished_cons.
          apply IH. exists trace, out, mid. split; first done. split; last done.
          by destruct out.
      + intros [[y|e] [mid [Ha Hrest]]].
        * destruct Hrest as (tail & Htail & ->).
          apply IH in Htail as (steps & out & final & Hscan & Hfin & ->).
          exists (Wrote y false :: steps), out, final. split.
          -- econstructor; last exact Hscan. by exists (Returned y).
          -- split; [by destruct out|by rewrite finished_cons].
        * destruct Hrest as [-> ->]. exists (FailedAt None :: repeat Skipped (length us)), (Raised e), mid.
          split; first by constructor; exists (Raised e).
          split; [by apply (proj2 (skip_reclaim us e mid mid))|by rewrite /finished fmap_cons skipped].
  Qed.

  Lemma tuple_exact us xs t w r after :
    contents (arrays args) TuplePayload w t = Some xs -> length xs = length us ->
    parse simple (length us) us t w r after <-> collect us xs w r after.
  Proof.
    intros Ht Hlen. by rewrite (exact_count simple us t xs w r after Ht Hlen) collect_exact.
  Qed.

  Lemma one a t x w r after :
    contents (arrays args) TuplePayload w t = Some [x] ->
    parse simple 1 [a] t w r after <->
      exists out, step a x w out after /\ r = single_result out.
  Proof.
    intros Ht. change 1 with (length [a]).
    rewrite (tuple_exact [a] [x] t w r after Ht eq_refl). simpl. split.
    - intros [[y|e] [mid [Ha Hrest]]].
      + destruct Hrest as (tail & [-> ->] & ->). by exists (Returned y).
      + destruct Hrest as [-> ->]. by exists (Raised e).
    - intros [[y|e] [Ha ->]].
      + exists (Returned y), after. split; first done. by exists (omitted 0).
      + by exists (Raised e), after.
  Qed.
End Units.
