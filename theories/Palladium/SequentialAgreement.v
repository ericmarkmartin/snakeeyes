From iris.program_logic Require Import adequacy.
From SnakeEyes.Palladium Require Import Lockstep.

(* Unlike a global simulation, the invariant can mention the current
   world. Both directions keep the same process, state and step count. *)
Section Prefix.
  Context {Term Value World : Type}.
  Variable src dst : sequential Term Value World.
  Variable inv : Term -> World -> Prop.
  Local Notation before := (sequential_language src).
  Local Notation after := (sequential_language dst).

  Definition agrees_on :=
    ∀ p σ q τ, inv p σ -> advance src p σ q τ ->
      advance dst p σ q τ ∧ inv q τ.

  Lemma preserve_prefix p σ n κ end_state :
    agrees_on -> inv p σ ->
    nsteps (Λ:=before) n ([p],σ) κ end_state ->
    nsteps (Λ:=after) n ([p],σ) κ end_state ∧
    ∃ q τ, end_state = ([q],τ) ∧ inv q τ.
  Proof.
    remember ([p],σ) as start. intros Hmove Hstart Hrun. revert p σ Heqstart Hstart.
    induction Hrun as [start|n start middle stop obs rest Hstep _ IH];
      intros p σ -> Hstart.
    - split; [exact (nsteps_refl (Λ:=after) ([p],σ))|by exists p,σ].
    - apply sequential_step in Hstep as (q & τ & -> & -> & Hstep).
      destruct (Hmove _ _ _ _ Hstart Hstep) as [Hdest Hnext].
      destruct (IH q τ eq_refl Hnext) as [Hsteps Hlast]. split; last done.
      eapply (nsteps_l (Λ:=after) _ _ ([q],τ) _ [] _); last exact Hsteps.
      by eapply (step_atomic (Λ:=after) _ _ _ _ [] [] []).
  Qed.
End Prefix.

Section Both.
  Context {Term Value World : Type}.
  Variable src dst : sequential Term Value World.
  Variable inv : Term -> World -> Prop.
  Local Notation before := (sequential_language src).
  Local Notation after := (sequential_language dst).
  Hypothesis forward : agrees_on src dst inv.
  Hypothesis backward : agrees_on dst src inv.

  Theorem prefix_steps p σ n κ end_state :
    inv p σ ->
    (nsteps (Λ:=before) n ([p],σ) κ end_state <->
     nsteps (Λ:=after) n ([p],σ) κ end_state).
  Proof.
    intros H. split; intros Hsteps.
    - exact (proj1 (preserve_prefix _ _ _ _ _ _ _ _ forward H Hsteps)).
    - exact (proj1 (preserve_prefix _ _ _ _ _ _ _ _ backward H Hsteps)).
  Qed.

  (* The reverse direction is also needed for prefix safety.
     Extra outcomes, including stuck successors, must be covered. *)
  Theorem prefix_safe p σ post :
    (∀ v, result_term src v = result_term dst v) ->
    inv p σ -> adequate (Λ:=before) NotStuck p σ post ->
    adequate (Λ:=after) NotStuck p σ post.
  Proof.
    intros Hval Hstart Hgood. apply adequate_alt.
    intros threads final [n [κ Hsteps]]%erased_steps_nsteps.
    destruct (preserve_prefix _ _ _ _ _ _ _ _ backward Hstart Hsteps)
      as (Hsource & q & τ & [= -> ->] & Hinv).
    have Hr : rtc (erased_step (Λ:=before)) ([p],σ) ([q],τ).
    { apply erased_steps_nsteps. by exists n,κ. }
    split.
    - intros v tail [= -> <-]. rewrite -Hval in Hr.
      exact (adequate_result _ _ _ _ Hgood [] _ _ Hr).
    - intros e _ He. apply list_elem_of_singleton in He as ->.
      destruct (adequate_not_stuck _ _ _ _ Hgood _ _ q eq_refl Hr (ltac:(by left)))
        as [[v Hv]|(obs & t & υ & forks & _ & _ & Hmove)].
      + apply (of_to_val (Λ:=before) q v) in Hv as <-. left. exists v.
        change (to_val (l:=after) (result_term src v) = Some v).
        rewrite Hval. apply (to_of_val (Λ:=after)).
      + right. exists [],t,υ,[]. split; first done. split; first done.
        exact (proj1 (forward _ _ _ _ Hinv Hmove)).
  Qed.
End Both.
