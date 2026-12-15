From Stdlib Require Import List ZArith Bool Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseUnits.

(* Relate the original O-only parser to the same flat-unit machine as
   O&. A bare O publishes a borrow, which never requests cleanup. *)
Section Objects.
  Context {W O E : Type}.
  Variable args : parser W O E.

  Definition objects : unit_model W O unit O E :=
    Units args (fun _ => [79%Z]) (fun _ x => succeed (x,false))
      (fun _ _ _ _ _ => False).

  Definition project (r : api_result (list O) E) : report O E :=
    match r with Returned xs => accepted xs | Raised e => rejected e end.

  Definition pad n (r : report O E) : answer O E :=
    let store := fun x => match x with Some y => Stored y | None => Unchanged end in
    Answer ((store <$> writes r) ++ repeat Unchanged (n - length (writes r))) (status r).

  Lemma object_format n extra bytes :
    matches_body (body objects n (repeat tt (n + extra))) bytes <->
      matches (Pattern n extra 0) bytes.
  Proof.
    have Hspell (us : list unit) :
      flat_map (spelling objects) us = repeat 79%Z (length us).
    { induction us as [|a us IH]; first done. simpl. by rewrite IH. }
    rewrite /body !Hspell length_take length_drop repeat_length /matches /format /=.
    rewrite (Nat.min_l n (n+extra) ltac:(lia)).
    replace (n + extra - n) with extra by lia.
    rewrite Nat.add_0_r app_nil_r.
    destruct extra as [|extra].
    - by rewrite Nat.add_0_r Nat.eqb_refl.
    - have H : (n =? n + S extra)%nat = false by apply Nat.eqb_neq; lia.
      by rewrite H.
  Qed.

  Definition object_steps xs n : list (progress O) :=
    ((fun x => Wrote x false) <$> xs) ++ repeat Skipped (n - length xs).

  Lemma object_scan us xs w steps r after :
    length xs <= length us ->
    scan objects us xs w steps r after <->
      steps = object_steps xs (length us) /\ r = Returned tt /\ after = w.
  Proof.
    revert us steps. induction xs as [|x xs IH]; intros us steps Hlen.
    - rewrite /object_steps /= Nat.sub_0_r. split.
      + by intros H; inversion H.
      + intros [-> [-> ->]]. constructor.
    - destruct us as [|a us]; simpl in Hlen; first lia.
      have Htail : length xs <= length us by lia.
      change (object_steps (x::xs) (length (a::us))) with (Wrote x false :: object_steps xs (length us)).
      split.
      + intros H. inversion H as [|? ? ? ? ? ? ? Hfail|? ? ? ? ? ? ? ? ? ? ? Hstep Hscan]; subst.
        * by destruct Hfail as [Hbad _].
        * destruct Hstep as [[= -> ->] ->]. apply (IH us _ Htail) in Hscan as [-> Hrest]. done.
      + intros [-> Hout]. econstructor; [split; reflexivity|]. by apply (IH us _ Htail).
  Qed.

  Lemma stored_list xs n :
    finished (object_steps xs n) (@Returned unit E tt) = pad n (accepted xs).
  Proof.
    rewrite /finished /object_steps /pad /accepted /= fmap_app length_fmap.
    f_equal. f_equal.
    - by rewrite -!list_fmap_compose.
    - induction (n - length xs) as [|k IH]; first done. cbn [repeat]. by rewrite fmap_cons IH.
  Qed.

  Lemma object_run us xs w r after :
    length xs <= length us ->
    convert_all objects us xs w r after <->
      r = pad (length us) (accepted xs) /\ after = w.
  Proof.
    intros Hlen. split.
    - intros (steps & out & mid & Hscan & Hfinish & ->).
      apply (object_scan us xs w steps out mid Hlen) in Hscan as [-> [-> ->]].
      by rewrite stored_list.
    - intros [-> ->]. exists (object_steps xs (length us)), (Returned tt), w.
      by rewrite object_scan // stored_list.
  Qed.

  Lemma can_project min max t w r after :
    unpack_tuple args min max t w r after ->
    exists supplied, preflight objects min max t w supplied after /\ r = project supplied.
  Proof.
    intros H. have Hshape : (exists xs, unpack args min max w t = accepted xs) \/
                            (exists why, unpack args min max w t = rejected why).
    { rewrite /unpack. destruct (contents _ _ _ _); last by right; eexists.
      destruct (_ && _)%bool; [by left; eexists|by right; eexists]. }
    rewrite /unpack_tuple in H.
    destruct Hshape as [[xs Hxs]|[why Hwhy]].
    - rewrite Hxs complete_accepted in H. destruct H as [-> ->].
      exists (Returned xs). rewrite preflight_unpack /unpack_tuple Hxs complete_accepted. done.
    - rewrite Hwhy complete_rejected in H. destruct H as [e [-> Hraise]].
      exists (Raised e). rewrite preflight_unpack /unpack_tuple Hwhy complete_rejected.
      split; last done. by exists e.
  Qed.

  Theorem object_equiv n count t w r after :
    parse objects n (repeat tt count) t w r after <->
    exists out, unpack_tuple args n count t w out after /\ r = pad count out.
  Proof.
    rewrite /parse repeat_length.
    split.
    - intros [[xs|e] [ready [Hpre H]]].
      + apply preflight_unpack in Hpre.
        destruct (unpack_success _ _ _ _ _ _ _ Hpre eq_refl) as (ys & _ & [_ Hle] & Heq & _).
        injection Heq as Heq. apply (inj (fmap (@Some O))) in Heq. subst ys.
        apply object_run in H; last by rewrite repeat_length.
        destruct H as [-> ->]. rewrite repeat_length. by exists (accepted xs).
      + apply preflight_unpack in Hpre. destruct H as [-> ->]. exists (rejected e).
        rewrite /pad /rejected /= Nat.sub_0_r. done.
    - intros [out [Hout ->]]. destruct (can_project _ _ _ _ _ _ Hout) as [[xs|e] [Hpre ->]].
      + exists (Returned xs), after. split; first done.
        destruct (unpack_success _ _ _ _ _ _ _ Hout eq_refl) as (ys & _ & [_ Hle] & Heq & _).
        injection Heq as Heq. apply (inj (fmap (@Some O))) in Heq. subst ys.
        rewrite object_run; [by rewrite repeat_length|by rewrite repeat_length].
      + exists (Raised e), after. rewrite /pad /rejected /= Nat.sub_0_r. done.
  Qed.
End Objects.
