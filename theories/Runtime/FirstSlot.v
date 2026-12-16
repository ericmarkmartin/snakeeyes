From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed ParseArgs
  ArgumentSlots TupleView GraphArguments ArgumentChoice RequiredObject.

(* A caller can also initialize the first output itself. If the
   tuple supplies no word, a successful parse forwards the old one. *)
Definition choose_slot {W O E} (m : parser W O E) p t fallback : effect W O E :=
  λ w out after, ∃ r, parse m TupleInput p (Some t) w r after ∧ out = selected fallback r.

Section Slot.
  Context `{Countable Id}.
  Variable system typ : Id.
  Local Notation model := (arguments system typ).
  Local Notation report_at := (receipt system typ).
  Implicit Types (h : object_heap Id) (t fallback : Id).

  Definition omitted p h t := required p = 0 ∧ read_tuple h t = Some [].
  Definition chosen p h t fallback := selected fallback (report_at p h t).

  Lemma chosen_exact p h t fallback :
    effect_at (choose_slot model p t fallback) h (chosen p h t fallback) h.
  Proof.
    intros out after. split.
    - intros (r & Hparse & ->). apply receipt_exact in Hparse as [-> ->]. done.
    - intros [-> ->]. exists (report_at p h t). split; last done. by apply receipt_exact.
  Qed.

  Lemma omission p h t :
    omitted p h t <-> report_at p h t = accepted [].
  Proof.
    unfold omitted, receipt, unpack. change (contents _ _ h t) with (read_tuple h t).
    destruct (read_tuple h t) as [[|x xs]|] eqn:Hs.
    - destruct (required p); first by split.
      split; [by intros [Hneq _]|by intros Hbad].
    - destruct (_ && _)%bool; split; [by intros [_ He]|done|by intros [_ He]|done].
    - split; [by intros [_ He]|done].
  Qed.

  Lemma from_default p h t fallback :
    omitted p h t -> chosen p h t fallback = Returned fallback.
  Proof. intros Hempty. by rewrite /chosen (proj1 (omission p h t) Hempty). Qed.

  Lemma no_first p h t :
    omitted p h t -> ¬ ∃ out after, first_object model p t h out after.
  Proof.
    intros Hempty (out & after & r & Hparse & Hgives).
    apply receipt_exact in Hparse as [-> _].
    rewrite (proj1 (omission _ _ _) Hempty) in Hgives.
    destruct out; last by destruct Hgives as [Hbad _].
    by destruct Hgives as [_ [more Hbad]].
  Qed.

  (* This equivalence explains exactly which old values may be
     ignored. An arity error and a wrong type both avoid the load. *)
  Lemma written_or_raised p h t fallback :
    ¬ omitted p h t <-> gives_first (report_at p h t) (chosen p h t fallback).
  Proof.
    rewrite omission. unfold chosen, receipt, unpack.
    change (contents _ _ h t) with (read_tuple h t).
    destruct (read_tuple h t) as [[|x xs]|].
    - destruct (required p); last by split.
      split; first by intros Hbad; exfalso; apply Hbad.
      by intros [_ [rest Hbad]].
    - destruct (_ && _)%bool; last by split.
      split; [intros _; split; first done; by eexists|done].
    - by split.
  Qed.

  Theorem exact_without_default p h t :
    ¬ omitted p h t -> effect_at (first_object model p t) h (head_result system typ p h t) h.
  Proof.
    intros Hready out after. split.
    - intros (r & Hparse & Hfirst). apply receipt_exact in Hparse as [-> ->].
      split; last done. by apply first_determined.
    - intros [-> ->]. exists (report_at p h t). split; first by apply receipt_exact.
      by apply (written_or_raised p h t t).
  Qed.

  Context {V : Type}.
  Variable encode : Id -> V.

  Definition prepared p h t (old : V) fallback :=
    omitted p h t -> old = encode fallback ∧ live h fallback.

  Lemma ignore_previous p h t old fallback :
    ¬ omitted p h t -> prepared p h t old fallback.
  Proof. by intros Hbad Homit. Qed.

  Lemma required_prepared p h t old fallback :
    0 < required p -> prepared p h t old fallback.
  Proof. intros Hmin [Heq _]. lia. Qed.

  Theorem first_word p h t old tail fallback :
    heap_closed h -> prepared p h t old fallback ->
    let r := report_at p h t in
    let words := patch encode (old :: tail) (writes r) in
    match chosen p h t fallback with
    | Returned x => status r = Returned tt ∧ live h x ∧ ∃ rest, words = encode x :: rest
    | Raised e => status r = Raised e ∧ words = old :: tail
    end.
  Proof.
    intros Hclosed Hready r words.
    destruct (base.decide (omitted p h t)) as [Homit|Hgiven].
    - destruct (Hready Homit) as [Hold Hlive]. unfold words, chosen, r.
      rewrite Hold (proj1 (omission _ _ _) Homit). split; first done. split; first done.
      by exists tail.
    - have Hfirst : gives_first r (chosen p h t fallback) by apply written_or_raised.
      destruct (chosen p h t fallback) as [x|e] eqn:Hx.
      + have Hpicked : first_object model p t h (Returned x) h.
        { exists r. split; last done. by apply receipt_exact. }
        destruct (first_from_tuple _ _ _ _ _ _ Hpicked) as (xs & Htuple & _).
        have Hlive := tuple_live h t (x :: xs) Hclosed Htuple.
        destruct Hfirst as [Hs [rest Hw]].
        split; first done. split; first by inversion Hlive.
        unfold words. rewrite Hw. by eexists.
      + destruct Hfirst as [Hs Hw]. split; first done. by unfold words; rewrite Hw.
  Qed.
End Slot.
