From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects Integral IntegerWidths IndexedInteger
  Conversion NumberSize.

(* The older conversion model describes a completed index operation.
   Its world may already include dropping the result with no exception
   pending. Relate the two models at a given receiver and input world. *)
Section Projection.
  Context {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable policy : overflow_policy W O E.
  Variable old : conversion_model W O E.
  Local Notation release := (IndexedInteger.release m).
  Local Notation report := (raise_integer (base m) OutsideRange).
  Local Notation original := (index_size old long_max).
  Implicit Types (item tmp cls : O) (w mid after : W) (err : option O) (n : Z).

  Definition shared_index item w :=
    forall out after, invoke_index (indexed_model m) item w out after ->
      index_value old item w out after.

  Lemma shared_answer item w tmp n mid after :
    shared_index item w ->
    index m item w (Returned (tmp,n)) mid -> release tmp None mid after ->
    index_value old item w (Returned n) after.
  Proof.
    intros Hshare Hi Hd. apply Hshare.
    exists (Returned (tmp,n)), mid. split; first done. by exists mid.
  Qed.

  Definition covers_large item err w :=
    forall tmp n mid out ready after, index m item w (Returned (tmp,n)) mid ->
      ~in_field true 64 n ->
      large_result m policy item err n mid out ready ->
      release tmp (pending out) ready after -> original item err w out after.

  Theorem projection_iff item err w :
    shared_index item w ->
    (forall out after, number_size m policy item err w out after ->
      original item err w out after) <-> covers_large item err w.
  Proof.
    intros Hshare. split.
    - intros H tmp n mid out ready after Hi Hbad Hlate Hd. apply H.
      exists (Returned (tmp,n)), mid. split; first done.
      exists ready. split; last done. by apply large.
    - intros Hlate out after ([[tmp n]|e] & mid & Hi & Hnext).
      + destruct Hnext as (ready & Hconvert & Hd).
        change (convert_index m policy item err n mid out ready) in Hconvert.
        destruct (decide (in_field true 64 n)) as [Hfit|Hbad].
        * apply (small _ _ _ _ _ _ _ _ Hfit) in Hconvert as [-> ->].
          apply IndexFits; last exact Hfit. exact (shared_answer item w tmp n mid after Hshare Hi Hd).
        * apply (Hlate tmp n mid out ready after Hi Hbad); last done. by apply large.
      + destruct Hnext as [-> ->]. apply IndexError. apply Hshare. by exists (Raised e), mid.
  Qed.

  (* Sufficient conditions for retaining the old contract. Reporting
     and clearing the initial overflow must cancel observationally.
     Only the caller-selected branch needs to move release past
     formatting, and only for reachable oversized results. *)
  Definition transparent_overflow item w :=
    forall tmp n mid e raised, index m item w (Returned (tmp,n)) mid ->
      ~in_field true 64 n -> report mid e raised ->
      is_overflow policy e = true /\
      forall ready, clear_overflow policy e raised ready -> ready = mid.

  Definition exchange_release item err w :=
    forall tmp n mid cls e ready after, err = Some cls ->
      index m item w (Returned (tmp,n)) mid -> ~in_field true 64 n ->
      replace_error policy cls item mid e ready ->
      release tmp (Some e) ready after ->
      exists earlier, release tmp None mid earlier /\ overflow_error old cls earlier e after.

  Lemma transparent_projection item err w :
    shared_index item w -> transparent_overflow item w -> exchange_release item err w ->
    covers_large item err w.
  Proof.
    intros Hshare Hclear Hexchange tmp n mid out ready after Hi Hbad Hlarge Hd.
    destruct Hlarge as [(e & _ & Hreport & Hno)|(e & cleared & Hcaught & Hrecover)].
    - have Hyes := proj1 (Hclear tmp n mid _ _ Hi Hbad Hreport). congruence.
    - destruct Hcaught as (raised & Hreport & _ & Hcleared).
      have Heq := proj2 (Hclear tmp n mid e raised Hi Hbad Hreport) cleared Hcleared.
      subst cleared. destruct err as [cls|].
      + destruct Hrecover as (other & -> & Hr).
        destruct (Hexchange tmp n mid cls other ready after eq_refl Hi Hbad Hr Hd)
          as (earlier & Hdrop & Hraise).
        eapply IndexOverflow with (n:=n) (mid:=earlier) (cls:=cls); [done| |exact Hbad|done].
        exact (shared_answer item w tmp n mid earlier Hshare Hi Hdrop).
      + destruct Hrecover as [-> ->]. apply IndexClipped; [done| |exact Hbad].
        exact (shared_answer item w tmp n mid after Hshare Hi Hd).
  Qed.

  Corollary transparent_clip item w :
    shared_index item w -> transparent_overflow item w ->
    forall out after, number_size m policy item None w out after ->
      original item None w out after.
  Proof.
    intros Hshare Hclear. apply projection_iff; first done. by apply transparent_projection.
  Qed.
End Projection.
