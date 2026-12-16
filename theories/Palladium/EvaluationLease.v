From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Evaluation.
From SnakeEyes.Palladium Require Import EvaluationSetup.

(* Continue past setup only on a present value. Both absence with
   a clear indicator and an exceptional exit skip the continuation. *)
Definition on_present {W A B E} (run : A -> effect W (option B) E) (a : option A) :=
  match a with Some x => run x | None => succeed None end.

Definition with_present {W A B E} (setup : effect W (option A) E)
    (run : A -> effect W (option B) E) := chain setup (on_present run).

Section Optional.
  Context {W A B E : Type}.
  Variable setup : effect W (option A) E.
  Variable run : A -> effect W (option B) E.

  Lemma with_present_cases w out u :
    with_present setup run w out u <->
      (∃ a t, setup w (Returned (Some a)) t ∧ run a t out u) ∨
      (out = Returned None ∧ setup w (Returned None) u) ∨
      ∃ e, out = Raised e ∧ setup w (Raised e) u.
  Proof.
    split.
    - intros ([[a|]|e] & mid & Hinit & Hnext).
      + left. by exists a,mid.
      + destruct Hnext as [-> ->]. right. by left.
      + destruct Hnext as [-> ->]. right. right. by exists e.
    - intros [(a & t & Hinit & Hnext)|[[-> Hnone]|(e & -> & Hfail)]].
      + by exists (Returned (Some a)),t.
      + by exists (Returned None),u.
      + by exists (Raised e),u.
  Qed.

End Optional.

Section Lease.
  Context {W A B E R : Type}.
  Variable setup : effect W (option A) E.
  Variable run : A -> effect W (option B) E.
  Variable release : R -> option E -> W -> W -> Prop.
  Variable token : R.

  (* In the success case the next operation receives responsibility
     for release. On both early exits setup must release immediately. *)
  Definition defer_release : effect W (option (R * A)) E :=
    λ w out u, match out with
      | Returned (Some (owner,a)) => owner = token ∧ setup w (Returned (Some a)) u
      | Returned None => ∃ t, setup w (Returned None) t ∧ release token None t u
      | Raised e => ∃ t, setup w (Raised e) t ∧ release token (Some e) t u
      end.

  Lemma cleanup_with_present w out u :
    cleanup release token (with_present setup run) w out u <->
    with_present defer_release (finish_temporary release run) w out u.
  Proof.
    rewrite with_present_cases. split.
    - intros (last & Hrun & Hdrop).
      apply with_present_cases in Hrun as [(a & t & Hinit & Hnext)|[[-> Hnone]|(e & -> & Herr)]].
      + left. exists (token,a),t. split; first done. by exists last.
      + right. left. split; first done. by exists last.
      + right. right. exists e. split; first done. by exists last.
    - intros [([owner a] & t & [-> Hinit] & last & Hnext & Hdrop)|
        [[-> (last & Hnone & Hdrop)]|(e & -> & last & Herr & Hdrop)]].
      + exists last. split; last done. apply with_present_cases. left. by exists a,t.
      + exists last. split; last done. apply with_present_cases. right. by left.
      + exists last. split; last done. apply with_present_cases. right. right. by exists e.
  Qed.
End Lease.

Section Lifting.
  Context {W A B E : Type}.

  Lemma chain_present (setup : effect W A E) (run : A -> effect W (option B) E) w r u :
    with_present (present setup) run w r u <-> chain setup run w r u.
  Proof.
    rewrite /with_present /present chain_assoc. apply continue_equivalent.
    intros a v out t. split.
    - by intros (x & mid & [-> ->] & Hrun).
    - intros Hrun. by exists (Returned (Some a)),v.
  Qed.

  Lemma present_chain (first : effect W A E) (next : A -> effect W B E) w out u :
    present (chain first next) w out u <->
    with_present (present first) (λ a, present (next a)) w out u.
  Proof. rewrite chain_present. apply chain_assoc. Qed.

  Lemma present_equivalent (left right : effect W B E) :
    (∀ w r u, left w r u <-> right w r u) ->
    ∀ w r u, present left w r u <-> present right w r u.
  Proof.
    intros H w r u. split; intros (x & t & Hfirst & Hrest);
      exists x,t; split; [by apply H|done|by apply H|done].
  Qed.
End Lifting.
