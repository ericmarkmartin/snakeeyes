From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram IteratorAcquisition
  Lookup Dictionary Names Modules ImportCache RelativeNames ImportLevel ImportHooks
  CacheProgram Ledger CacheLedger.

Section Fetch.
  Context {W O E : Type}.
  Variable dict : W -> O -> bool.
  Variable item attr : O -> effect W O E.
  Variable missing : O -> E -> W -> E -> W -> Prop.

  Definition select b : effect W O E := λ w,
    if dict w b then checked_get item (λ _,true) missing b w else attr b w.
End Fetch.

Section Full.
  Context {W A O P E : Type}.
  Variable m : hooks W A O P E.
  Variable dict : W -> O -> bool.
  Local Notation ns := (names (module_ops (registry (resolution (engine m))))).
  Local Notation read k := (λ b,get (lookups ns) k b (import_key m)).

  Lemma select_exact b w out after :
    (dict w b = true ↔ dictionary (dictionaries ns) w b) ->
    select dict (read Item) (read Attribute)
      (λ _ e,key_error m (import_key m) (Some e)) b w out after ↔
    fetch m b w out after.
  Proof.
    intros Hdict. unfold select. split.
    - destruct (dict w b) eqn:Hd.
      + intros ([f|e] & t & Hread & Hnext);
          apply BuiltinsDict; try by apply Hdict.
        * by exists (Returned f),t.
        * by exists (Raised e),t.
      + intros H. apply BuiltinsObject; last done. by intros Hbad; apply Hdict in Hbad.
    - intros H. inversion H as [r t Hyes Hread|r t Hno Hread]; subst.
      + apply Hdict in Hyes. rewrite Hyes. destruct Hread as ([f|e] & mid & Hget & Hnext).
        * by exists (Returned f),mid.
        * by exists (Raised e),mid.
      + destruct (dict w b); last done. by exfalso; apply Hno, Hdict.
  Qed.
End Full.

Section Diagnostic.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (world S Id).
  Local Notation give := (issued_roots Some).

  (* Replacement consumes the old pending indicator and installs the
     new one. Neither lives in the ordinary root multiset. *)
  Definition counted_error (explain : S -> Id * S) (w : W) :=
    let r := explain w.1 in (r.1,(r.2,w.2)).
  Lemma track_reject (explain : S -> Id * S) :
    tracks ∅ give (reject (reported explain)) (reject (reported (counted_error explain))).
  Proof.
    intros s rs out t ts. rewrite right_id. split.
    - intros (e & -> & -> & [= -> ->]). split; [by exists (explain s).1|by rewrite right_id].
    - intros [(e & -> & -> & ->) ->]. exists (explain s).1. by rewrite right_id.
  Qed.

  Lemma track_select (dict : S -> Id -> bool) item attr read field
      (explain : Id * Id -> S -> Id * S) b :
    tracks ∅ give (item b) (read b) -> tracks ∅ give (attr b) (field b) ->
    tracks ∅ give (select dict item attr (λ x e,reported (explain (x,e))) b)
      (select (λ w,dict w.1) read field
        (λ x e,reported (counted_error (explain (x,e)))) b).
  Proof.
    intros Hi Ha s rs out t ts. unfold select. cbn [fst].
    destruct (dict s b); last apply Ha.
    destruct out as [f|e]; first by rewrite !checked_returned Hi.
    rewrite !checked_raised. split.
    - intros [[_ Hbad]|(old & [u us] & Hread & _ & He & Ht)]; first discriminate.
      apply Hi in Hread as [Hread ->]. injection Ht as -> ->.
      split; last done. right. by exists old,u.
    - intros [[[ _ Hbad]|(old & u & Hread & _ & He & ->)] ->]; first discriminate.
      right. exists old,(u,rs ⊎ ∅). split; first by apply Hi; rewrite right_id.
      done.
  Qed.
End Diagnostic.
