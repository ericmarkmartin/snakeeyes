From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Truth Text Indexed ParseArgs ParseUnits
  ParseSimple ParseChoice ParsePrefix ParseStrings ParseScalars.
Local Open Scope Z_scope.

(* p can change which bytes a later y sees, whether its borrow
   succeeds, and even whether its zero-termination check is safe. *)
Definition binary counted := Format Binary counted.
Definition units counted : list (scalar + format) := [inl Predicate;inr (binary counted)].
Definition test_result {B E} (b : bool) (r : unit_result (write B) E) :=
  match r with
  | Returned _ => Returned b
  | Raised (_,e) => Raised e
  end.

Section Test.
  Context {W O B K T E : Type}.
  Variable sm : scalar_model W O E.
  Variable bm : string_model W O B K T E.
  Local Notation left := (scalars sm).
  Local Notation right := (borrowed_strings bm).
  Definition model := choice left right.
  Definition permit := requirements (λ (_ : scalar) _ _, True) (permitted bm).
  Definition safe x y w :=
    forall b mid, truth sm x w (Returned b) mid -> scan_safe bm y mid.

  Theorem admission t c x y w :
    contents (arrays (ParseScalars.arguments sm)) TuplePayload w t = Some [x;y] ->
    safe_parse model permit t 2 (units c) w <-> (if c then True else safe x y w).
  Proof.
    intros Ht. rewrite (safe_exact model permit t (units c) [x;y] w Ht eq_refl).
    rewrite /permit /model.
    rewrite (safe_prepend (ParseScalars.arguments sm) ParseScalars.spelling
      (ParseScalars.convert sm) right (permitted bm) Predicate [binary c] x [y] w).
    destruct c.
    - split; first done. intros _ n mid Hn. by split.
    - split.
      + intros H b mid Hb. refine (proj1 (H (truth_int IsTrue b) mid _)).
        apply truth_exact. by exists (Returned b).
      + intros H n mid Hn. apply truth_exact in Hn as ([b|e] & Hb & He); last discriminate.
        split; last done. exact (H b mid Hb).
  Qed.

  Theorem parsed c x y w r after :
    convert_all model (units c) [x;y] w r after <->
      (exists e, truth sm x w (Raised e) after /\ r = stopped 1 e) \/
      exists b mid out, truth sm x w (Returned b) mid /\
        ParseStrings.convert bm (binary c) y mid out after /\
        r = prefix (inl (truth_int IsTrue b)) (map_answer inr (single out)).
  Proof.
    rewrite /model.
    rewrite (prepend (ParseScalars.arguments sm) ParseScalars.spelling
      (ParseScalars.convert sm) right Predicate [binary c] x [y] w).
    split.
    - intros [(e & Ha & ->)|(v & mid & tail & Ha & Htail & ->)];
        apply truth_exact in Ha as ([b|err] & Hb & He); try discriminate.
      + injection He as ->. left. by exists err.
      + injection He as ->. apply convert_one in Htail as (out & Ho & ->).
        right. by exists b,mid,out.
    - intros [(e & H & ->)|(b & mid & out & H & Ho & ->)].
      + left. exists e. split; last done. apply truth_exact. by exists (Raised e).
      + right. exists (truth_int IsTrue b),mid,(single out). split.
        * apply truth_exact. by exists (Returned b).
        * split; last done. apply convert_one. by exists out.
  Qed.

  Definition checked x y w (result : api_result bool E) written after :=
    (exists e, truth sm x w (Raised e) after /\ result = Raised e /\ written = None) \/
    exists b mid out, truth sm x w (Returned b) mid /\
      ParseStrings.convert bm (binary false) y mid out after /\
      result = test_result b out /\ written = writes out.

  (* A known callback and a known borrow suffice to evaluate the late
     check. There is no assumption about the bytes in the initial world. *)
  Variable x y : O.
  Variable w mid ready : W.
  Variable b : bool.
  Variable key : B.
  Variable n first : Z.
  Hypothesis test : forall r after, truth sm x w r after ->
    r = Returned b /\ after = mid.
  Hypothesis view : forall r after, borrow bm y mid r after ->
    r = Returned (key,n) /\ after = ready.
  Hypothesis length_read : strlen bm ready key = Some first.

  Lemma readable : safe x y w.
  Proof.
    intros flag changed Hchange. destruct (test _ _ Hchange) as [_ ->].
    intros p count last Hget. destruct (view _ _ Hget) as [[= -> ->] ->].
    by exists first.
  Qed.

  Theorem checked_result result written after :
    checked x y w result written after ->
    written = Some (Some key,None) /\
    if first =? n then result = Returned b /\ after = ready
    else exists e, result = Raised e /\ report bm EmbeddedByteZero y ready e after.
  Proof.
    intros [(e & H & _)|(flag & changed & out & H & Hout & -> & ->)];
      destruct (test _ _ H) as [Heq He]; first discriminate.
    injection Heq as ->. subst changed.
    apply (binary_ready bm (binary false) y mid key n ready out after eq_refl view) in Hout.
    rewrite /finish_bytes /= length_read in Hout.
    destruct (first =? n); first by destruct Hout as [-> ->].
    destruct Hout as (e & -> & Hfail). split; first done. by exists e.
  Qed.
End Test.
