From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Integral
  IntegerWidths IndexedInteger.
Local Open Scope Z_scope.

(* PyLong_AsLong releases the temporary obtained via __index__ before
   installing an overflow exception. PyLong_AsLongLong can already have
   set that exception when it releases the same temporary. *)
Inductive conversion_order := ReleaseFirst | ReportFirst.

Section Signed.
  Context {W O E : Type}.
  Variable m : indexed_integer W O E.
  Local Notation ints := (base m).
  Local Notation drop := (release m).
  Local Notation report := (raise_integer ints OutsideRange).
  Local Notation checked := (in_range_or_raise m true 64).
  Implicit Types (x tmp : O) (w mid after : W) (n z : Z) (e : E).

  Definition finish order (r : O * Z) : effect W Z E :=
    match order with
    | ReleaseFirst => chain (cleanup drop r.1 (succeed r.2)) checked
    | ReportFirst => cleanup drop r.1 (checked r.2)
    end.

  (* A direct integer, including a subclass, takes no temporary. *)
  Definition signed order x : effect W Z E := λ w,
    match integer_payload ints w x with
    | Some n => checked n w
    | None => chain (index m x) (finish order) w
    end.

  Lemma as_long_stages x w out after :
    as_long m x w out after <->
    chain (extract (indexed_model m) CheckedSigned x) checked w out after.
  Proof.
    split.
    - intros H. inversion H as [err u Hget| |n u _ Hget Hfit|n u err last _ Hget Hbad Herr];
        subst; try discriminate.
      + by exists (Raised err), after.
      + exists (Returned n), after. split; first done. by apply range_returned.
      + exists (Returned n), u. split; first done. by apply range_raised.
    - intros ([n|e] & mid & Hget & Hthen).
      + destruct out as [z|e].
        * apply range_returned in Hthen as (Hfit & -> & ->).
          by apply Fits.
        * apply range_raised in Hthen as [Hbad Herr].
          by eapply Overflow with (n:=n) (mid:=mid).
      + destruct Hthen as [-> ->]. by apply ExtractionError.
  Qed.

  Theorem signed_long x w out after :
    signed ReleaseFirst x w out after <-> as_long m x w out after.
  Proof.
    rewrite as_long_stages /signed /chain /extract /indexed_model /=.
    destruct (integer_payload ints w x) as [n|] eqn:Hpayload.
    - split; [intros H; by exists (Returned n), w|by intros (r & u & [-> ->] & H)].
    - symmetry. apply chain_assoc.
  Qed.

  Theorem signed_long_long x w out after :
    signed ReportFirst x w out after <-> as_long_long m x w out after.
  Proof. done. Qed.

  Definition overflow order tmp w e after :=
    match order with
    | ReleaseFirst => exists u, drop tmp None w u /\ report u e after
    | ReportFirst => exists u, report w e u /\ drop tmp (Some e) u after
    end.

  Lemma finish_returned order tmp n w z after :
    finish order (tmp,n) w (Returned z) after <->
    z = n /\ in_field true 64 n /\ drop tmp None w after.
  Proof.
    destruct order; simpl.
    - rewrite chain_returned. split.
      + intros (v & mid & (u & [[= ->] ->] & Hd) & Hreport).
        apply range_returned in Hreport as (Hn & -> & ->). done.
      + intros (-> & Hn & Hd). exists n, after. split; first by exists w.
        by apply range_returned.
    - split.
      + intros (mid & Hcheck & Hd). apply range_returned in Hcheck as (Hn & -> & ->). done.
      + intros (-> & Hn & Hd). exists w. split; last done. by apply range_returned.
  Qed.

  Lemma finish_raised order tmp n w e after :
    finish order (tmp,n) w (Raised e) after <->
    ~in_field true 64 n /\ overflow order tmp w e after.
  Proof.
    destruct order; simpl.
    - rewrite chain_raised. split.
      + intros [(mid & [Hbad _] & _)|(v & mid & (u & [[= ->] ->] & Hd) & Hreport)].
        * discriminate.
        * apply range_raised in Hreport as [Hn Herr]. split; first done. by exists mid.
      + intros [Hn (mid & Hd & Herr)]. right. exists n, mid.
        split; first by exists w. by apply range_raised.
    - split.
      + intros (mid & Hreport & Hd). apply range_raised in Hreport as [Hn Herr].
        split; first done. by exists mid.
      + intros [Hn (mid & Herr & Hd)]. exists mid. split; last done. by apply range_raised.
  Qed.

  Lemma signed_returned order x w z after :
    integer_payload ints w x = None ->
    signed order x w (Returned z) after <->
    exists tmp mid, index m x w (Returned (tmp,z)) mid /\
      in_field true 64 z /\ drop tmp None mid after.
  Proof.
    intros Hpayload. rewrite /signed Hpayload chain_returned. split.
    - intros ([tmp n] & mid & Hindex & Hdone).
      apply finish_returned in Hdone as (-> & Hfit & Hd). by exists tmp, mid.
    - intros (tmp & mid & Hindex & Hfit & Hd).
      exists (tmp,z), mid. split; first done. by apply finish_returned.
  Qed.

  Definition failed order x w e after :=
    index m x w (Raised e) after \/
    exists tmp n mid, index m x w (Returned (tmp,n)) mid /\
      ~in_field true 64 n /\ overflow order tmp mid e after.

  Lemma signed_raised order x w e after :
    integer_payload ints w x = None ->
    signed order x w (Raised e) after <-> failed order x w e after.
  Proof.
    intros Hpayload. rewrite /signed Hpayload chain_raised. split.
    - intros [Hfail|([tmp n] & mid & Hindex & Hdone)]; first by left.
      right. exists tmp, n, mid. split; first done. by apply finish_raised.
    - intros [Hfail|(tmp & n & mid & Hindex & Hdone)]; first by left.
      right. exists (tmp,n), mid. split; first done. by apply finish_raised.
  Qed.

  Lemma success_agrees order x w n after :
    signed order x w (Returned n) after <-> as_long m x w (Returned n) after.
  Proof.
    rewrite -signed_long.
    destruct (integer_payload ints w x) as [v|] eqn:Hx.
    - by rewrite /signed Hx.
    - by rewrite !signed_returned.
  Qed.

  (* Exactly the failed observations need checking to use the simpler
     narrow contract for both functions. This is a one-way refinement:
     an abstract model can include additional possible failures. *)
  Definition covers_failures x w :=
    integer_payload ints w x = None ->
    forall e after, failed ReportFirst x w e after -> failed ReleaseFirst x w e after.

  Lemma narrow_iff x w :
    (forall out after, as_long_long m x w out after -> as_long m x w out after) <->
    covers_failures x w.
  Proof.
    split.
    - intros H Hx e after Hfail. apply (signed_raised ReleaseFirst x w e after Hx).
      apply signed_long. apply H. apply signed_long_long.
      by apply (signed_raised ReportFirst x w e after Hx).
    - intros H [z|e] after Hlong.
      + apply (success_agrees ReportFirst). by apply signed_long_long.
      + apply signed_long. apply signed_long_long in Hlong.
        destruct (integer_payload ints w x) as [n|] eqn:Hx.
        * by rewrite /signed Hx in Hlong *.
        * apply (signed_raised ReleaseFirst x w e after Hx). apply (H Hx).
          by apply (signed_raised ReportFirst x w e after Hx).
  Qed.

  (* A sufficient local condition permits moving reporting past release
     on the particular temporaries reachable from this invocation. *)
  Lemma commute_sufficient x w :
    (forall tmp n mid e after, index m x w (Returned (tmp,n)) mid ->
      ~in_field true 64 n -> overflow ReportFirst tmp mid e after ->
      overflow ReleaseFirst tmp mid e after) ->
    covers_failures x w.
  Proof.
    intros H Hx e after [Hbad|(tmp & n & mid & Hindex & Hlarge & Hover)]; first by left.
    right. exists tmp, n, mid. split; first done. split; first done.
    exact (H tmp n mid e after Hindex Hlarge Hover).
  Qed.

  Lemma quiet_release x w :
    (forall tmp n mid, index m x w (Returned (tmp,n)) mid -> ~in_field true 64 n ->
      forall err u v, drop tmp err u v <-> v = u) ->
    covers_failures x w.
  Proof.
    intros H. apply commute_sufficient.
    intros tmp n mid e after Hindex Hn (u & Herr & Hd).
    apply (H tmp n mid Hindex Hn) in Hd. subst after.
    exists mid. split; last done. by apply (H tmp n mid Hindex Hn).
  Qed.

  Lemma known_value order x w n :
    integer_payload ints w x = Some n -> in_field true 64 n ->
    effect_at (signed order x) w (Returned n) w.
  Proof.
    intros Hx Hfit [z|e] after; rewrite /signed Hx.
    - rewrite range_returned. split; first by intros [_ [-> ->]].
      by intros [[= ->] ->].
    - rewrite range_raised. split; [intros [? _]; contradiction|intros [? _]; discriminate].
  Qed.
End Signed.
