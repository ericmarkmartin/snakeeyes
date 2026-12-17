From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus.

Lemma outside_value e σ u τ : c_step e σ u τ -> to_val e = None.
Proof. intros H. exact (@language.val_stuck c_lang e σ [] u τ [] H). Qed.

Lemma call_nonvalue K a vs : to_val (plug K (invoke_c a vs)) = None.
Proof.
  destruct (to_val (plug K (invoke_c a vs))) eqn:Hv; last done.
  destruct (@ectx_language.fill_val c_ectx_lang K (invoke_c a vs)
    (ex_intro _ _ Hv)). discriminate.
Qed.

Section Actions.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : positional (W * state) Id Id.
  Local Notation step := (move_c ptr imports fallback).

  Definition service_command K (s : service Id) : command Id Id (task Id) context :=
    match s with
    | Immediate v err => Continue (Running (plug K (of_val v))) err
    | Invoke f xs => Request f xs K
    end.

  Lemma internal_action e σ next τ w err act after :
    c_step e σ next τ ->
    step (Running e) ((w,σ),err) act after <->
    ∃ q t, c_step e σ q t ∧ act = Continue (Running q) err ∧ after = (w,t).
  Proof.
    intros Hstep. split.
    - intros H. inversion H; subst.
      + eexists _, _. by repeat split; eassumption.
      + exfalso. by eapply external_irreducible.
      + exfalso. by eapply external_irreducible.
      + apply outside_value in Hstep. discriminate.
    - intros (q & t & H & -> & ->). by constructor.
  Qed.

  Lemma imported_action K a vs σ w err act after :
    σ.(st_fntbl) !! a = None ->
    step (Running (plug K (invoke_c a vs))) ((w,σ),err) act after <->
    ∃ s u, imports a vs w err s u ∧ act = service_command K s ∧ after = (u,σ).
  Proof.
    intros Haddr. split.
    - intros H. inversion H; subst.
      + exfalso. by eapply external_irreducible.
      + apply invoke_unique in H0 as [-> [-> ->]]. eexists (Immediate _ _), _. by repeat split; eassumption.
      + apply invoke_unique in H0 as [-> [-> ->]]. eexists (Invoke _ _), _. by repeat split; eassumption.
      + have Hnv := call_nonvalue K a vs. rewrite -H1 in Hnv. discriminate.
    - intros ([v e|f xs] & u & H & -> & ->); by constructor.
  Qed.

  Lemma returned_action r σ w act after :
    step (Running (of_val (exit_value ptr r))) ((w,σ),pending r) act after <->
      act = Respond r ∧ after = (w,σ).
  Proof.
    split; last by intros [-> ->]; constructor.
    intros H. inversion H; subst.
    - match goal with H : c_step _ _ _ _ |- _ => apply outside_value in H end. discriminate.
    - match goal with H : plug ?K (invoke_c ?a ?vs) = _ |- _ =>
        have Hnv := call_nonvalue K a vs; rewrite H in Hnv end. discriminate.
    - match goal with H : plug ?K (invoke_c ?a ?vs) = _ |- _ =>
        have Hnv := call_nonvalue K a vs; rewrite H in Hnv end. discriminate.
    - by rewrite (exit_value_inj ptr out r H4 H1).
  Qed.
End Actions.
