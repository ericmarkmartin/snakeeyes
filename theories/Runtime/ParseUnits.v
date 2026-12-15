From Stdlib Require Import List ZArith Bool Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs.

(* A flat positional format can mix unit types. A successful conversion
   returns a logical output and a request for cleanup on a later failure.
   An unsuccessful converter has already installed its exception. The
   failure can also report a write at the failing unit. This is independent
   of the pending error. It never registers that unit for rollback. *)
Definition unit_result (Y E : Type) := api_result (Y * bool) (option Y * E).
Definition unit_error {Y E} (r : unit_result Y E) :=
  match r with Returned _ => None | Raised (_,e) => Some e end.

Record unit_model (W O A Y E : Type) := Units {
  arguments : parser W O E;
  spelling : A -> text;
  advance : A -> O -> effect W (Y * bool) (option Y * E);
  dispose : A -> Y -> E -> W -> W -> Prop
}.
Arguments Units {W O A Y E} _ _ _ _.
Arguments arguments {W O A Y E} _.
Arguments spelling {W O A Y E} _.
Arguments advance {W O A Y E} _.
Arguments dispose {W O A Y E} _.

Inductive progress (Y : Type) :=
| Skipped
| FailedAt (written : option Y)
| Wrote (value : Y) (registered : bool).
Arguments Skipped {Y}.
Arguments FailedAt {Y} _.
Arguments Wrote {Y} _ _.

Inductive cell_state (Y : Type) :=
| Unchanged
| Refused
| Stored (value : Y)
| Disposed (value : Y).
Arguments Unchanged {Y}.
Arguments Refused {Y}.
Arguments Stored {Y} _.
Arguments Disposed {Y} _.

Definition initial {Y} (step : progress Y) : cell_state Y :=
  match step with
  | Skipped => Unchanged
  | FailedAt None => Refused
  | FailedAt (Some y) => Stored y
  | Wrote y _ => Stored y
  end.
Definition finish {Y E} (out : api_result unit E) (step : progress Y) : cell_state Y :=
  match out, step with
  | Raised _, Wrote y true => Disposed y
  | _, _ => initial step
  end.

Record answer (Y E : Type) := Answer {
  outputs : list (cell_state Y);
  outcome : api_result unit E
}.
Arguments Answer {Y E} _ _.
Arguments outputs {Y E} _.
Arguments outcome {Y E} _.

Definition before_first {Y E} n e : answer Y E :=
  Answer (repeat Unchanged n) (Raised e).
Definition finished {Y E} (trace : list (progress Y)) (out : api_result unit E) :=
  Answer (finish out <$> trace) out.

Definition step_of {Y E} (r : unit_result Y E) :=
  match r with
  | Returned (y,b) => Wrote y b
  | Raised (written,_) => FailedAt written
  end.
Definition status_of {Y E} (r : unit_result Y E) : api_result unit E :=
  match r with Returned _ => Returned tt | Raised (_,e) => Raised e end.
Definition single {Y E} (r : unit_result Y E) :=
  Answer [initial (step_of r)] (status_of r).

Lemma pending_status {Y E} (r : unit_result Y E) :
  pending (status_of r) = unit_error r.
Proof. by destruct r as [[y b]|[written e]]. Qed.

Section Parse.
  Context {W O A Y E : Type}.
  Variable m : unit_model W O A Y E.

  Definition body n us : text :=
    flat_map (spelling m) (take n us) ++
    (if Nat.eqb n (length us) then [] else [124%Z]) ++
    flat_map (spelling m) (drop n us).

  (* The list contains one unit per input, with no nested sequences.
     Eight units fit the automatic cleanup array in getargs.c. *)
  Definition valid n us bytes :=
    n <= length us <= 8 /\ matches_body (body n us) bytes.

  Definition preflight n count t w (out : api_result (list O) E) after :=
    match contents (arrays (arguments m)) TuplePayload w t with
    | None => reject (raise (arguments m) NeedTuple) w out after
    | Some xs =>
        if (n <=? length xs)%nat && (length xs <=? count)%nat
        then succeed xs w out after
        else reject (raise (arguments m) WrongCount) w out after
    end.

  Lemma preflight_unpack n count t w out after :
    preflight n count t w out after <->
    unpack_tuple (arguments m) n count t w
      (match out with Returned xs => accepted xs | Raised e => rejected e end) after.
  Proof.
    rewrite /preflight /unpack_tuple /unpack.
    destruct (contents _ _ _ _) as [xs|]; first destruct (_ && _)%bool.
    - rewrite complete_accepted. destruct out as [ys|e]; last by split; intros [H _].
      rewrite /succeed /accepted. split; first by intros [[= ->] ->].
      intros [[= H] ->]. split; last done. by apply (inj (fmap (@Some O))) in H; subst.
    - rewrite complete_rejected /reject. destruct out as [ys|e].
      + split; intros [? [H _]]; discriminate.
      + split; intros [e' [[= ->] H]]; by exists e'.
    - rewrite complete_rejected /reject. destruct out as [ys|e].
      + split; intros [? [H _]]; discriminate.
      + split; intros [e' [[= ->] H]]; by exists e'.
  Qed.

  (* Check a unit's safety precondition only at the point of use.
     A callback in the prefix can establish or invalidate a later
     requirement. The parser never visits an absent optional input
     or a suffix following a failure. *)
  Fixpoint safe_scan (requirement : A -> O -> W -> Prop) us xs w : Prop :=
    match us,xs with
    | a::rest,x::tail => requirement a x w /\
        forall y b mid, advance m a x w (Returned (y,b)) mid ->
          safe_scan requirement rest tail mid
    | _,_ => True
    end.

  Definition safe_parse requirement t n us w :=
    forall xs ready, preflight n (length us) t w (Returned xs) ready ->
      safe_scan requirement us xs ready.

  Lemma unrestricted_scan us xs w : safe_scan (λ _ _ _, True) us xs w.
  Proof.
    revert xs w. induction us as [|a us IH]; intros [|x xs] w; done.
  Qed.

  Lemma safe_exact requirement t us xs w :
    contents (arrays (arguments m)) TuplePayload w t = Some xs ->
    length xs = length us ->
    safe_parse requirement t (length us) us w <-> safe_scan requirement us xs w.
  Proof.
    intros Ht Hlen. rewrite /safe_parse /preflight Ht Hlen Nat.leb_refl /= /succeed.
    split; [intros H; by apply H|by intros H ys mid [[= <-] ->]].
  Qed.

  (* Format order determines both the prefix of written outputs and the
     cleanup queue. A refusal never registers its own cleanup. *)
  Inductive scan : list A -> list O -> W -> list (progress Y) ->
                   api_result unit E -> W -> Prop :=
  | ScanEnd us w : scan us [] w (repeat Skipped (length us)) (Returned tt) w
  | ScanStop a us x xs w written e after :
      advance m a x w (Raised (written,e)) after ->
      scan (a::us) (x::xs) w (FailedAt written :: repeat Skipped (length us)) (Raised e) after
  | ScanNext a us x xs w y b mid steps out after :
      advance m a x w (Returned (y,b)) mid ->
      scan us xs mid steps out after ->
      scan (a::us) (x::xs) w (Wrote y b :: steps) out after.

  (* The failure path runs registered callbacks in increasing order.
     Well-behaved cleanup preserves the pending exception. It may change
     the world, including through a reentrant destructor. *)
  Fixpoint reclaim us steps e w after : Prop :=
    match us, steps with
    | [], [] => after = w
    | a::rest, Wrote y true :: tail =>
        exists mid, dispose m a y e w mid /\ reclaim rest tail e mid after
    | _::rest, _::tail => reclaim rest tail e w after
    | _, _ => False
    end.

  Definition complete us steps (out : api_result unit E) w after :=
    match out with
    | Returned _ => after = w
    | Raised e => reclaim us steps e w after
    end.

  Definition convert_all us xs w r after :=
    exists steps out mid, scan us xs w steps out mid /\
      complete us steps out mid after /\ r = finished steps out.

  Definition parse n us t w r after :=
    exists supplied ready, preflight n (length us) t w supplied ready /\
      match supplied with
      | Returned xs => convert_all us xs ready r after
      | Raised e => r = before_first (length us) e /\ after = ready
      end.

  Lemma scan_length us xs w steps out after :
    scan us xs w steps out after -> length steps = length us.
  Proof. intros H; induction H; simpl; rewrite ?repeat_length; congruence. Qed.

  Lemma output_count n us t w r after :
    parse n us t w r after -> length (outputs r) = length us.
  Proof.
    intros [[xs|e] [ready [_ H]]].
    - destruct H as (steps & out & mid & Hscan & _ & ->).
      rewrite /= length_fmap. exact (scan_length _ _ _ _ _ _ Hscan).
    - destruct H as [-> _]. by rewrite /= repeat_length.
  Qed.

  Lemma exact_count us t xs w r after :
    contents (arrays (arguments m)) TuplePayload w t = Some xs ->
    length xs = length us ->
    parse (length us) us t w r after <-> convert_all us xs w r after.
  Proof.
    intros Htuple Hlen. rewrite /parse /preflight Htuple Hlen Nat.leb_refl /= /succeed.
    split; [by intros [s [mid [[-> ->] H]]]|].
    intros H. by exists (Returned xs), w.
  Qed.

  Lemma convert_one a x w r after :
    convert_all [a] [x] w r after <->
    exists out, advance m a x w out after /\ r = single out.
  Proof.
    split.
    - intros (steps & status & mid & Hscan & Hend & ->).
      inversion Hscan as [|? ? ? ? ? written e ? Hfail|? ? ? ? ? y b ? ? ? ? Hok Htail]; subst.
      + simpl in Hend. subst. by exists (Raised (written,e)).
      + inversion Htail; subst. simpl in Hend. subst.
        exists (Returned (y,b)). split; first done. by destruct b.
    - intros ([[y b]|[written e]] & Ha & ->).
      + exists [Wrote y b], (Returned tt), after.
        split; [by econstructor; [eassumption|constructor]|by destruct b].
      + exists [FailedAt written], (Raised e), after. split; last done. by constructor.
  Qed.

  Lemma parse_one a t x w r after :
    contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    parse 1 [a] t w r after <->
    exists out, advance m a x w out after /\ r = single out.
  Proof.
    intros Ht. by rewrite (exact_count [a] t [x] w r after Ht eq_refl) convert_one.
  Qed.

  (* One registered output, followed by a unit that can fail after
     updating its own destination. Only the first unit is rolled back. *)
  Lemma rollback_pair a b x y w first mid written e failed after :
    advance m a x w (Returned (first,true)) mid ->
    advance m b y mid (Raised (written,e)) failed ->
    dispose m a first e failed after ->
    convert_all [a;b] [x;y] w
      (Answer [Disposed first;initial (FailedAt written)] (Raised e)) after.
  Proof.
    intros Ha Hb Hdrop. exists [Wrote first true;FailedAt written], (Raised e), failed.
    split; first by econstructor; [exact Ha|constructor].
    split; [by exists after|done].
  Qed.

  Lemma wrong_count n us t xs w r after :
    contents (arrays (arguments m)) TuplePayload w t = Some xs ->
    (length xs < n \/ length us < length xs) ->
    parse n us t w r after ->
    exists e, r = before_first (length us) e /\ raise (arguments m) WrongCount w e after.
  Proof.
    intros Htuple Hlen. have Hcount : ((n <=? length xs) && (length xs <=? length us))%nat = false.
    { apply andb_false_iff. destruct Hlen; [left|right]; by apply Nat.leb_gt. }
    rewrite /parse /preflight Htuple Hcount /reject.
    intros [s [mid [[e [-> He]] [-> ->]]]]. by exists e.
  Qed.
End Parse.
