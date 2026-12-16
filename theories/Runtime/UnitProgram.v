From Stdlib Require Import List Bool Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Indexed ParseArgs ParseUnits.

(* A deterministic converter worker for a flat positional format.
   The conversion and release functions see the world at their actual
   position in the parse. Absent optional arguments are skipped. *)
Section Worker.
  Context {W O A Y E : Type}.
  Variable m : unit_model W O A Y E.
  Variable visit : A -> O -> W -> unit_result Y E * W.
  Variable undo : A -> Y -> E -> W -> W.
  Hypothesis visits : ∀ a x, implements (advance m a x) (visit a x).
  Hypothesis undoes : ∀ a y e w last, dispose m a y e w last <-> last = undo a y e w.

  Fixpoint collect (us : list A) (xs : list O) w : list (progress Y) * api_result unit E * W :=
    match us,xs with
    | a::rest,x::tail =>
        match visit a x w with
        | (Returned (y,b),mid) =>
            let r := collect rest tail mid in (Wrote y b :: r.1.1,r.1.2,r.2)
        | (Raised (written,e),after) =>
            (FailedAt written :: repeat Skipped (length rest),Raised e,after)
        end
    | _,_ => (repeat Skipped (length us),Returned tt,w)
    end.

  Fixpoint unwind (us : list A) (steps : list (progress Y)) e w :=
    match us,steps with
    | a::rest,Wrote y true::tail => unwind rest tail e (undo a y e w)
    | _::rest,_::tail => unwind rest tail e w
    | _,_ => w
    end.

  Definition execute us xs w :=
    let r := collect us xs w in
    (finished r.1.1 r.1.2,
      match r.1.2 with Returned _ => r.2 | Raised e => unwind us r.1.1 e r.2 end).

  Lemma recorded us xs w steps out after :
    scan m us xs w steps out after -> (steps,out,after) = collect us xs w.
  Proof.
    induction 1 as [us w|a us x xs w written e after H|a us x xs w y b mid steps out after H _ IH].
    - by destruct us.
    - have Hstep := proj1 (visits a x w _ _) H.
      simpl. destruct (visit a x w) as [r last]. simpl in Hstep. by destruct Hstep as [<- <-].
    - have Hstep := proj1 (visits a x w _ _) H.
      simpl. destruct (visit a x w) as [r next].
      simpl in Hstep. destruct Hstep as [<- <-]. by rewrite -IH.
  Qed.

  Lemma collected us xs w :
    length xs <= length us ->
    let r := collect us xs w in scan m us xs w r.1.1 r.1.2 r.2.
  Proof.
    revert xs w. induction us as [|a us IH]; intros [|x xs] w Hlen;
      simpl in Hlen; try lia; try by constructor.
    have H := visits a x w. simpl. destruct (visit a x w) as [[[y b]|[p e]] mid].
    - econstructor; [by apply H|by apply IH; lia].
    - constructor. by apply H.
  Qed.

  Lemma unwound us steps e w last :
    length steps = length us ->
    reclaim m us steps e w last <-> last = unwind us steps e w.
  Proof.
    revert steps w. induction us as [|a us IH]; intros [|step steps] w H;
      simpl in *; try done. injection H as H.
    destruct step as [|written|y []]; try by apply IH.
    split.
    - intros (mid & Hu & Hlast). apply undoes in Hu. subst. by apply IH.
    - intros Hlast. eexists. split; [by apply undoes|]. by apply IH.
  Qed.

  Theorem converted us xs w r after :
    length xs <= length us ->
    convert_all m us xs w r after <-> r = (execute us xs w).1 /\ after = (execute us xs w).2.
  Proof.
    intros Hlen. have Hscan := collected us xs w Hlen. rewrite /execute.
    destruct (collect us xs w) as [[steps out] mid] eqn:Hc. simpl in Hscan.
    have Hfinish : ∀ last, complete m us steps out mid last <->
        last = match out with Returned _ => mid | Raised e => unwind us steps e mid end.
    { intros last. destruct out; first done. apply unwound. by eapply scan_length. }
    split.
    - intros (ys & status & next & H & Hlast & ->).
      apply recorded in H. rewrite Hc in H. injection H as -> -> ->.
      split; first done. by apply Hfinish.
    - intros [-> H]. exists steps,out,mid. split; first done. split; last done.
      by apply Hfinish.
  Qed.

  Variable signal : ParseArgs.problem -> W -> E * W.
  Hypothesis signals : ∀ why, raise (arguments m) why = reported (signal why).

  Definition prepare n count t w :=
    match contents (arrays (arguments m)) TuplePayload w t with
    | None => fail (signal NeedTuple) w
    | Some xs =>
        if (n <=? length xs)%nat && (length xs <=? count)%nat
        then ret xs w
        else fail (signal WrongCount) w
    end.

  Lemma prepared n count t :
    implements (preflight m n count t) (prepare n count t).
  Proof.
    intros w out after. rewrite /preflight /prepare !signals.
    destruct (contents _ _ _ _) as [xs|]; last exact (fail_ok (signal NeedTuple) w out after).
    destruct (_ && _)%bool; [exact (ret_ok xs w out after)|exact (fail_ok (signal WrongCount) w out after)].
  Qed.

  Definition invoke n us t w :=
    match prepare n (length us) t w with
    | (Returned xs,ready) => execute us xs ready
    | (Raised e,after) => (before_first (length us) e,after)
    end.

  Theorem parsed n us t w r after :
    parse m n us t w r after <->
      r = (invoke n us t w).1 /\ after = (invoke n us t w).2.
  Proof.
    have Hpre := prepared n (length us) t w. rewrite /invoke.
    destruct (prepare n (length us) t w) as [[xs|e] ready] eqn:H.
    - have Hlen : length xs <= length us.
      { rewrite /prepare in H. destruct (contents _ _ _ _) as [ys|]; last discriminate.
        destruct (_ && _)%bool eqn:Hin; last discriminate.
        apply andb_true_iff in Hin as [_ Ha]. apply Nat.leb_le in Ha.
        by injection H as <- _. }
      rewrite -(converted us xs ready r after Hlen).
      split.
      + intros (supplied & start & Hr & Hnext). apply Hpre in Hr as [-> ->]. done.
      + intros Hnext. exists (Returned xs),ready. split; [by apply Hpre|done].
    - split.
      + intros (supplied & start & Hr & Hnext). apply Hpre in Hr as [-> ->]. done.
      + intros Hnext. exists (Raised e),ready. split; [by apply Hpre|done].
  Qed.
End Worker.
