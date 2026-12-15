From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Runtime Require Import EffectLoop OnError WithIterator.

(* A world predicate must survive both exits. A returned value can
   additionally have a property that enables the next operation. *)
Definition valid_result {A E} (valid : A -> Prop) (out : api_result A E) :=
  match out with Returned x => valid x | Raised _ => True end.

Definition respects {W A E} (inv : W -> Prop) (valid : A -> Prop) (action : effect W A E) :=
  forall w out after, inv w -> action w out after -> inv after /\ valid_result valid out.

Section Composition.
  Context {W O A B E : Type}.
  Variable inv : W -> Prop.
  Variable valid : A -> Prop.
  Variable result : B -> Prop.
  Variable release : O -> option E -> W -> W -> Prop.
  Implicit Types (first : effect W A E).

  Lemma constant x :
    valid x -> respects (E:=E) inv valid (succeed x).
  Proof. by intros Hx w out last Hinv [-> ->]. Qed.

  Lemma stationary first (value : W -> A) :
    (forall w, effect_at first w (Returned (value w)) w) ->
    (forall w, inv w -> valid (value w)) -> respects inv valid first.
  Proof.
    intros Hfirst Hvalid w out after Hinv Hstep. apply Hfirst in Hstep as [-> ->].
    split; [done|by apply Hvalid].
  Qed.

  Lemma compose first (next : A -> effect W B E) :
    respects inv valid first -> (forall x, valid x -> respects inv result (next x)) ->
    respects inv result (chain first next).
  Proof.
    intros Hfirst Hnext w out after Hinv (r & mid & Hstep & Hthen).
    destruct (Hfirst _ _ _ Hinv Hstep) as [Hmid Hr]. destruct r as [x|e].
    - exact (Hnext x Hr _ _ _ Hmid Hthen).
    - by destruct Hthen as [-> ->].
  Qed.

  Lemma finalizer first obj :
    respects inv valid first ->
    (forall err w after, inv w -> release obj err w after -> inv after) ->
    respects inv valid (cleanup release obj first).
  Proof.
    intros Hfirst Hdrop w out after Hinv (mid & Hstep & Hrelease).
    destruct (Hfirst _ _ _ Hinv Hstep) as [Hmid Hr]. split; last done.
    exact (Hdrop _ _ _ Hmid Hrelease).
  Qed.

  Lemma unless_success first obj :
    respects inv valid first ->
    (forall e w after, inv w -> release obj (Some e) w after -> inv after) ->
    respects inv valid (on_error release obj first).
  Proof.
    intros Hfirst Hdrop w [v|e] after Hinv Hrun.
    - exact (Hfirst _ _ _ Hinv Hrun).
    - destruct Hrun as (mid & Hstep & Hrelease).
      destruct (Hfirst _ _ _ Hinv Hstep) as [Hmid _].
      split; [exact (Hdrop _ _ _ Hmid Hrelease)|done].
  Qed.

  Definition branch_valid (branch : A + B) :=
    match branch with inl c => valid c | inr v => result v end.

  Lemma loop (step : A -> effect W (A + B) E) :
    (forall c, valid c -> respects inv branch_valid (step c)) ->
    forall c, valid c -> respects inv result (iterate step c).
  Proof.
    intros Hstep c Hc w out after Hinv Hrun. revert Hc Hinv.
    induction Hrun as [c w d mid out last Hbranch Htail IH|
      c w v last Hbranch|c w e last Hbranch]; intros Hc Hinv.
    - destruct (Hstep c Hc _ _ _ Hinv Hbranch) as [Hmid Hd]. by apply IH.
    - exact (Hstep c Hc _ _ _ Hinv Hbranch).
    - exact (Hstep c Hc _ _ _ Hinv Hbranch).
  Qed.
End Composition.

Section Iterator.
  Context {W O M N A E : Type}.
  Variable inv : W -> Prop.
  Variable valid_it : O -> Prop.
  Variable valid : A -> Prop.
  Variable get : O -> effect W O E.
  Variable capture : W -> O -> M.
  Variable hint : O -> effect W N E.
  Variable serve : O -> M -> N -> effect W A E.
  Variable drop : O -> option E -> W -> W -> Prop.

  Lemma using_stream src :
    respects inv valid_it (get src) ->
    respects inv (λ _, True) (hint src) ->
    (forall it token n, valid_it it -> respects inv valid (serve it token n)) ->
    (forall it err w after, valid_it it -> inv w -> drop it err w after -> inv after) ->
    respects inv valid (using_iterator get capture hint serve drop src).
  Proof.
    intros Hget Hhint Hserve Hdrop.
    apply (compose inv valid_it _ _ _ Hget). intros it Hit w out last Hinv Hstep.
    exact (finalizer inv valid drop (work hint serve src it (capture w it)) it
      (compose inv (λ _, True) _ _ _ Hhint (λ n _, Hserve it (capture w it) n Hit))
      (λ err w after, Hdrop it err w after Hit) _ _ _ Hinv Hstep).
  Qed.
End Iterator.
