From Stdlib Require Import List ZArith Bool ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs PathConversion ParseUnits.

(* The same O& unit can refer to different converter operations. The
   profile supplies effects for the non-null call and for cleanup. *)
Definition converters {W O A Y E} args
    (call : A -> O -> effect W (Y * bool) (option Y * E)) dispose : unit_model W O A Y E :=
  Units args (fun _ => [79%Z; 38%Z]) call dispose.

Definition register {Y E} (out : api_result Y E) : unit_result Y E :=
  match out with Returned y => Returned (y,true) | Raised e => Raised (None,e) end.

Section Paths.
  Context {W O E : Type}.
  Variable args : parser W O E.
  Variable paths : path_model W O E.

  Definition path_units : unit_model W O path_kind O E :=
    converters args
      (fun kind x w out after => exists r,
        out = register r /\ convert paths kind x w r after)
      (fun _ y e => release paths y (Some e)).

  (* A successful first conversion transfers a new reference. The
     second conversion can fail, in which case that first reference
     must be consumed after the failure, with its exception pending. *)
  Inductive pair_cases k l x y w : answer O E -> W -> Prop :=
  | FirstFailure e after :
      convert paths k x w (Raised e) after ->
      pair_cases k l x y w (Answer [Refused; Unchanged] (Raised e)) after
  | SecondFailure a mid e failed after :
      convert paths k x w (Returned a) mid ->
      convert paths l y mid (Raised e) failed ->
      release paths a (Some e) failed after ->
      pair_cases k l x y w (Answer [Disposed a; Refused] (Raised e)) after
  | BothConverted a mid b after :
      convert paths k x w (Returned a) mid ->
      convert paths l y mid (Returned b) after ->
      pair_cases k l x y w (Answer [Stored a; Stored b] (Returned tt)) after.

  Lemma refused kind x w written e after :
    advance path_units kind x w (Raised (written,e)) after <->
    written = None /\ convert paths kind x w (Raised e) after.
  Proof.
    split; [intros [[y|e'] [He H]]; try discriminate; by injection He as -> ->|].
    intros [-> H]. by exists (Raised e).
  Qed.

  Lemma registered kind x w y b after :
    advance path_units kind x w (Returned (y,b)) after <->
    b = true /\ convert paths kind x w (Returned y) after.
  Proof.
    split; [intros [[z|e] [He H]]; try discriminate; by injection He as -> ->|].
    intros [-> H]. by exists (Returned y).
  Qed.

  Theorem paths_pair k l t x y w out after :
    contents (arrays args) TuplePayload w t = Some [x;y] ->
    parse path_units 2 [k;l] t w out after <-> pair_cases k l x y w out after.
  Proof.
    intros Ht. rewrite (exact_count path_units [k;l] t [x;y] w out after Ht eq_refl).
    split.
    - intros (steps & r & mid & Hscan & Hfinish & ->).
      inversion Hscan as [|? ? ? ? ? ? ? ? Hfirst|? ? ? ? ? a b ? ? ? ? Hfirst Hrest]; subst.
      + apply refused in Hfirst as [-> Hfirst]. simpl in Hfinish. subst. by constructor.
      + apply registered in Hfirst as [-> Hfirst].
        inversion Hrest as [|? ? ? ? ? ? ? ? Hsecond|? ? ? ? ? c d ? ? ? ? Hsecond Hend]; subst.
        * apply refused in Hsecond as [-> Hsecond]. simpl in Hfinish.
          destruct Hfinish as [final [Hrelease ->]]. by eapply SecondFailure; eassumption.
        * apply registered in Hsecond as [-> Hsecond]. inversion Hend; subst.
          simpl in Hfinish. subst. by econstructor; eauto.
    - intros Hcases. destruct Hcases.
      + exists [FailedAt None; Skipped], (Raised e), after. split; last done.
        constructor. by apply refused.
      + exists [Wrote a true; FailedAt None], (Raised e), failed.
        split; last by split; [exists after|].
        econstructor; first by apply registered; eauto. constructor. by apply refused.
      + exists [Wrote a true; Wrote b true], (Returned tt), after.
        split; last done. econstructor; first by apply registered; eauto.
        econstructor; first by apply registered; eauto. constructor.
  Qed.

  Lemma later_failure k l x y data w (cause : E -> W -> Prop) r after :
    view paths w x = Some (k,data) -> ~ In 0%Z data ->
    (forall out mid, convert paths l y w out mid -> exists e, out = Raised e /\ cause e mid) ->
    pair_cases k l x y w r after ->
    exists e failed, r = Answer [Disposed x; Refused] (Raised e) /\
      cause e failed /\ release paths x (Some e) failed after.
  Proof.
    intros Hx Hvalid Hy Hcases. destruct Hcases as
      [er last H1|a mid er bad last H1 H2 H3|a mid b last H1 H2];
      destruct (pass_through _ _ _ _ _ _ _ Hx Hvalid H1) as [Heq Hmid]; try discriminate;
      injection Heq as ->; subst mid; destruct (Hy _ _ H2) as [e [Hout Hcause]]; try discriminate.
    injection Hout as ->. by exists e, bad.
  Qed.

  Lemma both_values k l x y data data' w r after :
    view paths w x = Some (k,data) -> ~ In 0%Z data ->
    view paths w y = Some (l,data') -> ~ In 0%Z data' ->
    pair_cases k l x y w r after ->
    r = Answer [Stored x; Stored y] (Returned tt) /\ after = w.
  Proof.
    intros Hx Hvalid Hy Hvalid' Hcases. destruct Hcases as
      [er last H1|a mid er bad last H1 H2 H3|a mid b last H1 H2];
      destruct (pass_through _ _ _ _ _ _ _ Hx Hvalid H1) as [Heq Hmid]; try discriminate;
      injection Heq as ->; subst mid;
      destruct (pass_through _ _ _ _ _ _ _ Hy Hvalid' H2) as [Hout Hafter]; try discriminate.
    injection Hout as ->. by subst.
  Qed.
End Paths.
