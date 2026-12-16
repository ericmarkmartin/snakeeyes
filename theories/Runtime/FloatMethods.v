From Stdlib Require Import ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Floating Conversion
  IndexedInteger.
Require SnakeEyes.Runtime.ResultCheck.

(* Both public conversions inspect the same effective slots, but
   the unboxed conversion reads float subclasses directly. All
   arithmetic and rounding remains in the opaque floating profile. *)
Record float_methods (W O E D : Type) := FloatMethods {
  arithmetic : floating_model W O E D;
  indices : indexed_integer W O E;
  flags : W -> O -> number_feature -> bool;
  invoke_float : O -> effect W O E;
  invalid_float : O -> O -> W -> E -> W -> Prop;
  warn_float : O -> O -> effect W unit E;
  invalid_real : O -> W -> E -> W -> Prop
}.
Arguments FloatMethods {W O E D} _ _ _ _ _ _ _.
Arguments arithmetic {W O E D} _.
Arguments indices {W O E D} _.
Arguments flags {W O E D} _.
Arguments invoke_float {W O E D} _.
Arguments invalid_float {W O E D} _.
Arguments warn_float {W O E D} _.
Arguments invalid_real {W O E D} _.

Section Methods.
  Context {W O E D : Type}.
  Variable p : float_methods W O E D.
  Local Notation fp := (arithmetic p).
  Local Notation payload := (float_payload fp).
  Local Notation drop := (release (indices p)).
  Implicit Types (x tmp y : O) (w mid ready next after : W) (d : D).

  Definition boxed d := build fp (BoxFloat d).
  Definition exact w x := flags p w x ExactFloat.
  Definition has_float w x := match payload w x with Some _ => true | None => false end.
  Definition checks := ResultCheck.CheckResult payload exact (warn_float p) (invalid_float p).
  Definition read := ResultCheck.read checks.
  Definition exact_payload := forall w x, exact w x = true -> has_float w x = true.
  Definition after_warning := forall x tmp w after,
    has_float w tmp = true -> warn_float p x tmp w (Returned tt) after ->
    has_float after tmp = true.

  Definition nonexact := ResultCheck.nonexact checks.
  Definition checked := ResultCheck.checked checks.

  Definition slot_double x :=
    chain (invoke_float p x) (fun tmp => cleanup drop tmp (checked x tmp)).

  (* An exact return transfers its root unchanged. For a subclass,
     release the temporary before allocating a fresh exact box. *)
  Definition finish_float x tmp : effect W O E := fun w =>
    if exact w tmp then succeed tmp w
    else chain (cleanup drop tmp (nonexact x tmp)) boxed w.
  Definition slot_float x := chain (invoke_float p x) (finish_float x).

  (* The internal index protocol can return an integer subclass.
     The acquired identity stays live through PyLong_AsDouble and
     is released with any conversion error already pending. *)
  Definition index_double x :=
    chain (index (indices p) x)
      (fun item => cleanup drop (fst item) (extract fp LongValue (fst item))).

  Lemma read_at tmp w d :
    payload w tmp = Some d -> effect_at (read tmp) w (Returned d) w.
  Proof. exact (ResultCheck.read_at checks tmp w d). Qed.

  Lemma invoked_error x w e after :
    effect_at (invoke_float p x) w (Raised e) after ->
    effect_at (slot_double x) w (Raised e) after /\
    effect_at (slot_float x) w (Raised e) after.
  Proof. intros H. split; by apply chain_error_at. Qed.

  Lemma exact_slot x tmp w mid :
    effect_at (invoke_float p x) w (Returned tmp) mid ->
    exact mid tmp = true -> effect_at (slot_float x) w (Returned tmp) mid.
  Proof.
    intros Hi He. eapply chain_success_at; first exact Hi.
    by intros out after; rewrite /finish_float He.
  Qed.

  Lemma exact_slot_double x tmp w mid d out after :
    effect_at (invoke_float p x) w (Returned tmp) mid ->
    exact mid tmp = true -> payload mid tmp = Some d ->
    slot_double x w out after <-> out = Returned d /\ drop tmp None mid after.
  Proof.
    intros Hi He Hd. change (ResultCheck.exact checks mid tmp = true) in He.
    rewrite /slot_double (chain_at _ _ _ _ _ Hi).
    split.
    - intros (ready & H & Hdrop). rewrite /checked /ResultCheck.checked He in H.
      by apply (read_at _ _ _ Hd) in H as [-> ->].
    - intros [-> Hdrop]. exists mid. split; last done.
      rewrite /checked /ResultCheck.checked He. by apply (read_at _ _ _ Hd).
  Qed.

  Lemma invalid_result x tmp mid out after :
    payload mid tmp = None ->
    cleanup drop tmp (nonexact x tmp) mid out after <->
      exists e ready, out = Raised e /\ invalid_float p x tmp mid e ready /\
        drop tmp (Some e) ready after.
  Proof. exact (ResultCheck.invalid_result checks drop x tmp mid out after). Qed.

  Lemma strict_result x tmp mid d out after :
    payload mid tmp = Some d ->
    cleanup drop tmp (nonexact x tmp) mid out after <->
      (exists e ready, out = Raised e /\ warn_float p x tmp mid (Raised e) ready /\
        drop tmp (Some e) ready after) \/
      (exists v ready, out = Returned v /\ warn_float p x tmp mid (Returned tt) ready /\
        payload ready tmp = Some v /\ drop tmp None ready after).
  Proof. exact (ResultCheck.strict_result checks drop x tmp mid d out after). Qed.

  Lemma nonexact_double x tmp w mid out after :
    effect_at (invoke_float p x) w (Returned tmp) mid -> exact mid tmp = false ->
    slot_double x w out after <-> cleanup drop tmp (nonexact x tmp) mid out after.
  Proof.
    intros Hi He. rewrite /slot_double (chain_at _ _ _ _ _ Hi).
    exact (ResultCheck.nonexact_at checks drop x tmp mid out after He).
  Qed.

  Lemma nonexact_float x tmp w mid out after :
    effect_at (invoke_float p x) w (Returned tmp) mid -> exact mid tmp = false ->
    slot_float x w out after <->
      chain (cleanup drop tmp (nonexact x tmp)) boxed mid out after.
  Proof.
    intros Hi He. by rewrite /slot_float (chain_at _ _ _ _ _ Hi) /finish_float He.
  Qed.

  Lemma index_returned x w d after :
    index_double x w (Returned d) after <->
    exists tmp n mid ready, index (indices p) x w (Returned (tmp,n)) mid /\
      extract fp LongValue tmp mid (Returned d) ready /\ drop tmp None ready after.
  Proof.
    rewrite /index_double chain_returned. split.
    - intros ([tmp n] & mid & H & ready & Hread & Hd). by exists tmp,n,mid,ready.
    - intros (tmp & n & mid & ready & H & Hread & Hd).
      exists (tmp,n),mid. split; first done. by exists ready.
  Qed.

  Lemma index_raised x w e after :
    index_double x w (Raised e) after <->
    index (indices p) x w (Raised e) after \/
    exists tmp n mid ready, index (indices p) x w (Returned (tmp,n)) mid /\
      extract fp LongValue tmp mid (Raised e) ready /\ drop tmp (Some e) ready after.
  Proof.
    rewrite /index_double chain_raised. split; intros [H|H]; try by left.
    - destruct H as ([tmp n] & mid & H & ready & Hread & Hd).
      right. by exists tmp,n,mid,ready.
    - destruct H as (tmp & n & mid & ready & H & Hread & Hd).
      right. exists (tmp,n),mid. split; first done. by exists ready.
  Qed.

  Definition matching_index := forall x tmp n w mid,
    index (indices p) x w (Returned (tmp,n)) mid ->
    integer_payload fp mid tmp = Some n.

  Lemma indexed_value x w tmp n mid out after :
    matching_index -> effect_at (index (indices p) x) w (Returned (tmp,n)) mid ->
    index_double x w out after <->
      cleanup drop tmp (convert_long fp (Some n)) mid out after.
  Proof.
    intros Hn Hi. have Hp := Hn x tmp n w mid (proj2 (Hi _ _) (conj eq_refl eq_refl)).
    rewrite /index_double (chain_at _ _ _ _ _ Hi) /cleanup.
    cbn [fst extract]. rewrite Hp.
    split.
    - intros (ready & [H _] & Hd). by exists ready.
    - intros (ready & H & Hd). exists ready. split; last done.
      split; first done. by destruct out.
  Qed.

  Lemma nonexact_apis x tmp w mid answer after :
    effect_at (invoke_float p x) w (Returned tmp) mid ->
    exact mid tmp = false ->
    effect_at (ResultCheck.finish checks drop x tmp) mid answer after ->
    effect_at (slot_double x) w answer after /\
      (forall out last, slot_float x w out last <->
        match answer with
        | Returned d => boxed d after out last
        | Raised e => out = Raised e /\ last = after end).
  Proof.
    intros Hi He Hfinish.
    have Hread : effect_at (cleanup drop tmp (nonexact x tmp)) mid answer after.
    { intros out last. rewrite /nonexact -(ResultCheck.nonexact_at checks drop x tmp mid out last He).
      exact (Hfinish out last). }
    split.
    - intros out last. rewrite (nonexact_double _ _ _ _ _ _ Hi He). exact (Hread out last).
    - intros out last. rewrite (nonexact_float _ _ _ _ _ _ Hi He).
      destruct answer; [exact (chain_at _ _ _ _ _ Hread out last)|
                        exact (chain_error_at _ _ _ _ _ Hread out last)].
  Qed.

  Lemma invalid_at x tmp w mid e ready after :
    effect_at (invoke_float p x) w (Returned tmp) mid ->
    exact mid tmp = false -> payload mid tmp = None ->
    effect_at (reject (A:=D) (invalid_float p x tmp)) mid (Raised e) ready ->
    (forall last, drop tmp (Some e) ready last <-> last = after) ->
    effect_at (slot_float x) w (Raised e) after /\
      effect_at (slot_double x) w (Raised e) after.
  Proof.
    intros Hi He Hnone Hr Hd.
    destruct (nonexact_apis x tmp w mid (Raised e) after Hi He
      (ResultCheck.invalid_at checks drop x tmp mid e ready after He Hnone Hr Hd))
      as [Hdouble Hfloat]. by split.
  Qed.

  Lemma warning_failed x tmp w mid e ready after :
    effect_at (invoke_float p x) w (Returned tmp) mid ->
    exact mid tmp = false -> has_float mid tmp = true ->
    effect_at (warn_float p x tmp) mid (Raised e) ready ->
    (forall last, drop tmp (Some e) ready last <-> last = after) ->
    effect_at (slot_float x) w (Raised e) after /\
      effect_at (slot_double x) w (Raised e) after.
  Proof.
    intros Hi He Hsub Hw Hd.
    destruct (nonexact_apis x tmp w mid (Raised e) after Hi He
      (ResultCheck.warning_failed checks drop x tmp mid e ready after He Hsub Hw Hd))
      as [Hdouble Hfloat]. by split.
  Qed.

  Lemma warned_at x tmp w mid ready d after :
    effect_at (invoke_float p x) w (Returned tmp) mid ->
    exact mid tmp = false -> has_float mid tmp = true ->
    effect_at (warn_float p x tmp) mid (Returned tt) ready ->
    payload ready tmp = Some d ->
    (forall last, drop tmp None ready last <-> last = after) ->
    effect_at (slot_double x) w (Returned d) after /\
    (forall out last, slot_float x w out last <-> boxed d after out last).
  Proof.
    intros Hi He Hsub Hw Hp Hd.
    exact (nonexact_apis x tmp w mid (Returned d) after Hi He
      (ResultCheck.warned_at checks drop x tmp mid ready d after He Hsub Hw Hp Hd)).
  Qed.
End Methods.
