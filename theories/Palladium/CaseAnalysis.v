From Stdlib Require Import Bool ssreflect.
From stdpp Require Import list tactics.
From SnakeEyes.Runtime Require Import Result.

(* Keep each outcome paired with its own abstract state. In particular,
   two identical exceptions need not describe the same post-state. *)
Definition cases (A E S : Type) := list (api_result A E * S).

Section Chain.
  Context {A B E S : Type}.
  Variable next : A -> S -> option (cases B E S).

  Definition apply_case (r : api_result A E) (s : S) :=
    match r with
    | Returned y => next y s
    | Raised e => Some [(Raised e, s)]
    end.

  Fixpoint chain_cases (source : cases A E S) : option (cases B E S) :=
    match source with
    | [] => Some []
    | (r,s)::rest =>
        match apply_case r s, chain_cases rest with
        | Some ys, Some zs => Some (ys ++ zs)
        | _, _ => None
        end
    end.

  Lemma case_covered source all r s :
    chain_cases source = Some all ->
    (r,s) ∈ source ->
    ∃ ys, apply_case r s = Some ys ∧ ys ⊆ all.
  Proof.
    revert all. induction source as [|[q t] rest IH]; first by inversion 2.
    intros all. simpl. destruct (apply_case q t) as [ys|] eqn:Hqt; last done.
    destruct (chain_cases rest) as [zs|] eqn:Hrest; last done.
    intros [= <-] Hin. apply elem_of_cons in Hin as [[= -> ->]|Hin].
    - exists ys. split; first done. intros path Hpath. by apply elem_of_app; left.
    - destruct (IH zs eq_refl Hin) as (rs & Hrs & Hsub).
      exists rs. split; first done. intros path Hpath. apply elem_of_app. by right; apply Hsub.
  Qed.

  (* Successful analysis also precludes invented cases. A caller
     result originates either from a visited success or from an error
     that skipped the caller. *)
  Theorem case_origin source all path :
    chain_cases source = Some all ->
    path ∈ all <->
    ∃ r s ys, (r,s) ∈ source ∧ apply_case r s = Some ys ∧ path ∈ ys.
  Proof.
    intros Hrun. split; last first.
    { intros (r & s & ys & Hin & Hstep & Hpath).
      destruct (case_covered _ _ _ _ Hrun Hin) as (zs & Hzs & Hsub).
      rewrite Hstep in Hzs. injection Hzs as <-. by apply Hsub. }
    revert all Hrun. induction source as [|[q t] rest IH].
    - intros all [= <-]. by inversion 1.
    - intros all. simpl. destruct (apply_case q t) as [ys|] eqn:Hqt; last done.
      destruct (chain_cases rest) as [zs|] eqn:Hrest; last done.
      intros [= <-] Hin. apply elem_of_app in Hin as [Hin|Hin].
      + exists q, t, ys. split; first by apply elem_of_cons; left. done.
      + destruct (IH _ eq_refl Hin) as (r & s & rs & Hr & Hstep & Hpath).
        exists r, s, rs. split; first by apply elem_of_cons; right. done.
  Qed.

  Lemma chain_defined source :
    is_Some (chain_cases source) <->
    ∀ y s, (Returned y,s) ∈ source -> is_Some (next y s).
  Proof.
    split.
    - intros [all Hrun] y s Hin.
      destruct (case_covered _ _ _ _ Hrun Hin) as (ys & Hys & _). by exists ys.
    - induction source as [|[r s] rest IH]; first by intros _; exists [].
      intros Hdefined. destruct IH as (zs & Hzs).
      { intros y t Hin. apply Hdefined. by apply elem_of_cons; right. }
      simpl. rewrite Hzs. destruct r as [y|e]; last by eexists.
      destruct (Hdefined y s ltac:(by apply elem_of_cons; left)) as (ys & Hys).
      simpl. rewrite Hys. by eexists.
  Qed.
End Chain.

Section Check.
  Context {A E S : Type}.
  Variable test : api_result A E -> S -> bool.

  Definition check_cases (analysis : option (cases A E S)) :=
    match analysis with
    | Some paths => forallb (λ p, test p.1 p.2) paths
    | None => false
    end.

  Lemma check_cases_sound analysis :
    check_cases analysis = true ->
    ∃ paths, analysis = Some paths ∧
      ∀ r s, (r,s) ∈ paths -> test r s = true.
  Proof.
    destruct analysis as [paths|]; last done.
    rewrite /check_cases forallb_forall. intros H. exists paths. split; first done.
    intros r s Hin. apply (H (r,s)). by apply list_elem_of_In.
  Qed.

  (* Only a computed report can provide a counterexample. A missing
     report may simply mean that the checker lacks information. *)
  Lemma check_cases_counterexample paths :
    check_cases (Some paths) = false ->
    ∃ r s, (r,s) ∈ paths ∧ test r s = false.
  Proof.
    induction paths as [|[r s] paths IH]; first done.
    rewrite /check_cases /=.
    destruct (test r s) eqn:Htest.
    - intros H. destruct (IH H) as (q & t & Hin & Hq). exists q, t. split; last done.
      by apply elem_of_cons; right.
    - intros _. exists r, s. split; last done. by apply elem_of_cons; left.
  Qed.
End Check.
