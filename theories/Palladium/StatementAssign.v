From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Lowering Phases PhaseRuns StageJob ManagerJobs
  StatementSlots WithTail WithTailRuns.

(* The RHS is evaluated before a slot is introduced or overwritten.
   Reading a missing name is still rejected by the expression checker.
   A fresh name is in scope for the rest of its suite. *)
Module LocalStore.
  Inductive destination (Place : Type) :=
    | Discard
    | Save (place : Place).
  Arguments Discard {Place}.
  Arguments Save {Place} _.
  Definition site := destination (option nat).

  Section Names.
    Context `{EqDecision Name}.
    Definition locate (dest : destination Name) names : site :=
      match dest with
      | Discard => Discard
      | Save name => Save (resolve name names)
      end.
    Definition after_names (dest : destination Name) names :=
      match dest with
      | Discard => names
      | Save name =>
          match resolve name names with
          | Some _ => names
          | None => name::names
          end
      end.

    Lemma existing name names i :
      locate (Save name) names = Save (Some i) -> i < length names.
    Proof. cbn [locate]. intros [= H]. by eapply resolve_bound. Qed.
  End Names.

  (* The first component contains the continuation's slots. The second
     component contains precisely the references to release before
     running it, including the old target on an identity assignment. *)
  Definition update {Id} (where_to : site) (v : Id) (xs : list Id) :=
    match where_to with
    | Save None => (v::xs,[])
    | Save (Some i) => write_back (Some i) (v::xs)
    | Discard => (xs,[v])
    end.
  Definition values {Id} place (v : Id) xs := (update place v xs).1.
  Definition leave {Id A E} (place : site) (out : local_result Id A E) :=
    match place with
    | Save None => close_slots None out
    | _ => out
    end.

  Lemma length_after `{EqDecision Name} {Id : Type} dest (names : list Name) (v : Id) xs :
    length xs = length names ->
    length (values (locate dest names) v xs) = length (after_names dest names).
  Proof.
    intros Hlen. destruct dest as [|name]; first done.
    rewrite /values /locate /after_names. destruct (resolve name names) as [i|].
    - cbn [update]. by rewrite write_back_size.
    - by simpl; rewrite Hlen.
  Qed.

  Lemma same_reference {Id} (xs : list Id) i x :
    xs !! i = Some x -> update (Save (Some i)) x xs = (xs,[x]).
  Proof. intros H. cbn [update]. by rewrite (write_back_at _ _ _ _ H) (list_insert_id _ _ _ H). Qed.

  Lemma pending_after {Id A E} place (out : local_result Id A E) :
    local_pending (leave place out) = local_pending out.
  Proof. by destruct place as [|[|]]. Qed.
End LocalStore.

Section Source.
  Context {W Id A E : Type}.
  Variable place : LocalStore.site.
  Variable rhs : list Id -> effect W Id E.
  Variable body : local_effect W Id A E.

  Definition assign_effect : local_effect W Id A E := λ xs w out t,
    ∃ r u, rhs xs w r u ∧
      match r with
      | Returned v => ∃ current,
          body (LocalStore.values place v xs) u current t ∧ out = LocalStore.leave place current
      | Raised e => out = (xs,Raised e) ∧ t = u
      end.

  Lemma assign_layout : keeps_layout body -> keeps_layout assign_effect.
  Proof.
    intros Hb xs w out t ([v|e] & u & _ & H); last by destruct H as [-> _].
    destruct H as (current & Hwork & ->). have He := Hb _ _ _ _ Hwork.
    destruct place as [|[i|]]; first done.
    - cbn [LocalStore.values LocalStore.update] in He. by rewrite write_back_size in He.
    - change (length (write_back None current.1).1 = length xs). by rewrite write_back_size He.
  Qed.
End Source.

Section Control.
  Context {State Id A E : Type}.
  Variable place : LocalStore.site.
  Local Notation output := (local_result Id A E).
  Variable eval : list Id -> sequential_job State (api_result Id E).
  Variable run : list Id -> sequential_job State output.

  Definition assign_job (xs : list Id) :=
    stage_job (eval xs) (λ v, map_job (run (LocalStore.values place v xs)) (LocalStore.leave place))
      (λ r, match r with Returned v => inr v | Raised e => inl (xs,Raised e) end).
End Control.

Section Runs.
  Context {W Id A E : Type}.
  Local Notation state := (W * option E)%type.
  Variable place : LocalStore.site.
  Variable rhs : list Id -> effect W Id E.
  Variable body : local_effect W Id A E.
  Variable eval : list Id -> sequential_job state (api_result Id E).
  Variable run : list Id -> sequential_job state (local_result Id A E).

  Theorem assign_exact xs w :
    job_effect (eval xs) w None (rhs xs w) pending ->
    (∀ v u, let ys := LocalStore.values place v xs in
       job_effect (run ys) u None (body ys u) local_pending) ->
    job_effect (assign_job place eval run xs) w None (assign_effect place rhs body xs w) local_pending.
  Proof.
    intros He Hb out σ. rewrite /assign_job stage_finishes. split.
    - intros ([v|e] & mid & Hrun & Hnext); apply He in Hrun as (u & Hrhs & ->).
      + apply map_finishes in Hnext as (current & Hwork & ->).
        apply (Hb v u) in Hwork as (t & Hwork & ->). exists t.
        split; last by rewrite LocalStore.pending_after. exists (Returned v),u. split; first done.
        by exists current.
      + destruct Hnext as [-> ->]. exists u. split; last done. by exists (Raised e),u.
    - intros (t & ([v|e] & u & Hrhs & Htail) & ->).
      + destruct Htail as (current & Hbody & ->). exists (Returned v),(u,None).
        split; first by apply He; exists u.
        apply map_finishes. exists current. split; last done.
        apply (Hb v u). exists t. by rewrite LocalStore.pending_after.
      + destruct Htail as [-> ->]. exists (Raised e),(u,Some e).
        split; last done. apply He. by exists u.
  Qed.
End Runs.
