From Stdlib Require Import Bool ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Indexed.
From SnakeEyes.Palladium Require Import Language Sequences Analysis PairAnalysis TruthSequence
  Select SelectReport.

Section Paths.
  Context {Id : Type}.
  Variable fault : Id.
  Variable consume : Id -> facts -> report.

  (* Consume facts before joining paths. Even equal returned identities
     can carry different refinements of the tested object. *)
  Definition fold_selection (s : selection Id) :=
    foldr (λ path rest, join_report (consume path.1 path.2) rest)
      (Report None (test_failure s)) (candidate_results s).

  Lemma selected_report s z info out :
    (z,info) ∈ candidate_results s ->
    admits fault (consume z info) out -> admits fault (fold_selection s) out.
  Proof.
    destruct s as [paths err]. rewrite /fold_selection /=.
    induction paths as [|[y a] paths IH]; first by rewrite elem_of_nil.
    rewrite elem_of_cons. intros [[= -> ->]|Hin] Hout.
    - eapply included_result; [apply (proj1 (covered_by_join _ _))|exact Hout].
    - eapply included_result; [apply (proj2 (covered_by_join _ _))|by apply IH].
  Qed.

  Lemma selection_failure s :
    test_failure s = true -> admits fault (fold_selection s) (Raised fault).
  Proof.
    destruct s as [paths err]. rewrite /fold_selection /=. intros ->.
    induction paths as [|[y a] paths IH]; first done.
    destruct IH as [IH _]. simpl. by rewrite IH orb_true_r.
  Qed.
End Paths.

(* A separate operand may have a published sequence row with a known
   relationship between classes. None permits any live object. An
   aliased right operand never requires its own row. *)
Definition neighbor := option (bool * facts).
Definition neighbor_after mode (method : option boolean_method) (other : neighbor) :=
  match other with
  | None => Facts None None
  | Some (shared,info) =>
      match method with
      | None => info
      | Some m => other_facts mode (behavior m) shared info
      end
  end.

(* Reusing the truth decision as a numeric fact requires the same
   stable count on both calls. The caller may reach a different
   object, or a boolean method may have answered independently. *)
Definition positive_values r :=
  Report (match success r with
    | Some i => if Z.leb 1 (upper_bound i)
      then Some (Interval (Z.max 1 (lower_bound i)) (upper_bound i))
      else None
    | None => None
    end) (exceptional r).

Lemma positive_values_sound {Id} (fault : Id) r n :
  (0 < n)%Z -> admits fault r (Returned n) ->
  admits fault (positive_values r) (Returned n).
Proof.
  rewrite /admits /covers /positive_values /=. destruct (success r) as [[a b]|]; last done.
  rewrite /contains /=. destruct (Z.leb_spec 1 b); simpl; lia.
Qed.

Definition own_measure (method : option boolean_method) known how (alias : bool) r :=
  match method, known, alias with
  | None, Some StoredLength, false =>
      match how with OrElse => positive_values r | AndThen => single_value 0 end
  | _, _, _ => r
  end.

Section Inference.
  Context {Id : Type} `{!EqDecision Id}.
  Variable mode : precision.
  Variable limit : Z.
  Variable method : option boolean_method.
  Variable x : Id.
  Variable other : neighbor.

  Definition measure_choice known how y (z : Id) info :=
    if bool_decide (z = x)
    then own_measure method known how (bool_decide (y = x)) (measure limit info)
    else measure limit (neighbor_after mode method other).

  Definition infer_measured_selection family how y info :=
    fold_selection (measure_choice (known_slot info) how y) <$>
      infer_selection mode limit family method how x y info.
End Inference.
