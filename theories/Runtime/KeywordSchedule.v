From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseKeywords
  ParseUnits ParseSchedule SchedulePrefix KeywordCode KeywordFlow KeywordRun KeywordStable
  KeywordScan.

(* Stable dictionaries admit a hidden cursor consisting of remaining
   entries and a possible lookup-failure index. A converter can change
   the runtime world freely while preserving this private cursor. *)
Section Lift.
  Context {W O A Y E : Type}.
  Local Notation state := (W * cursor (O:=O))%type.
  Variable m : unit_model W O A Y E.
  Variable raise_error : problem -> W -> E -> W -> Prop.

  Definition stay (rel : W -> W -> Prop) (s t : state) :=
    rel s.1 t.1 /\ t.2 = s.2.

  Definition lifted_arrays : array_model state O E :=
    let a := arrays (arguments m) in
    {| contents := λ kind s, contents a kind s.1;
       index_failure := λ why s e t, stay (λ w, index_failure a why w e) s t;
       release_item := λ x, stay (release_item a x);
       commit_list := λ x ys, stay (commit_list a x ys) |}.

  Definition lifted := Units
    (Parser lifted_arrays (λ why s e t, stay (λ w, raise (arguments m) why w e) s t))
    (spelling m)
    (λ a x s r t, stay (λ w, advance m a x w r) s t)
    (λ a y e, stay (dispose m a y e)).

  Definition read key : effect state (option O) E :=
    λ s out t, match look key s.2.1 s.2.2 with
    | Some (r,rest,next) => out = Returned r /\ t = (s.1,(rest,next))
    | None => exists e, out = Raised e /\ stay (λ w, raise_error LookupFailure w e) s t
    end.

  Definition controls : control state O E :=
    Control read (λ _ _ s t, t = s)
      (λ why s e t, stay (λ w, raise_error (abort stable why s.2).1 w e) s t).

  Lemma reclaim_exact us steps e w q after last :
    reclaim lifted us steps e (w,q) (after,last) <->
      reclaim m us steps e w after /\ last = q.
  Proof.
    revert steps w q.
    induction us as [|a us IH]; intros [|step steps] w q; cbn [reclaim]; try by intuition congruence.
    destruct step as [|v|y []]; try by apply IH.
    split.
    - intros ([mid fresh] & [Hu Hfresh] & Hnext). apply IH in Hnext as [Hrec ->].
      split; [by exists mid|exact Hfresh].
    - intros [(mid & Hu & Hnext) ->]. exists (mid,q).
      split; first done. by apply IH.
  Qed.

  Lemma complete_exact us steps out w q after last :
    complete lifted us steps out (w,q) (after,last) <->
      complete m us steps out w after /\ last = q.
  Proof. destruct out; first by simpl; intuition congruence. apply reclaim_exact. Qed.

  Lemma report_bound (task : code O) q :
    length (writes (report_of task q)) <= space task.
  Proof.
    rewrite /report_of /erase /= length_fmap.
    apply (run_bound (as_operations stable) task q _ _ (run_execute stable task q)).
  Qed.

  Local Notation plan := (prepared m raise_error).
  Local Notation run := (scan lifted controls).

  Definition agrees task := forall us w q steps out after,
    space task <= length us ->
    (exists last, run task us (w,q) steps out (after,last)) <->
    plan (report_of task q) us w steps out after.

  Lemma temporary_exact (keep : bool) x task us w q steps out after :
    agrees task -> (if keep then S (space task) else space task) <= length us ->
    (exists last, temporary lifted controls keep x (run task) us (w,q)
      steps out (after,last)) <->
    plan (if keep then prefix (Some x) (report_of task q) else report_of task q)
      us w steps out after.
  Proof.
    intros IH Hspace. destruct keep; last first.
    - rewrite -(IH us w q steps out after Hspace). split.
      + intros (last & mid & -> & H). by exists last.
      + intros (last & H). by exists last,(w,q).
    - destruct us as [|a us]; simpl in Hspace; first lia.
      rewrite supply; first by pose proof (report_bound task q); lia.
      split.
      + intros (last & reply & [mid current] & fresh & [Hv Heq] & -> & Hrun).
        simpl in Heq. subst current. exists reply,mid. split; first done.
        destruct reply as [[y b]|[v e]].
        * destruct Hrun as (tail & -> & Hrun). exists tail.
          split; first done. apply IH; first lia. by exists last.
        * destruct Hrun as (-> & -> & [= -> ->]). done.
      + intros ([[y b]|[v e]] & mid & Hv & Hrun).
        * destruct Hrun as (tail & -> & Hrun).
          apply IH in Hrun as [last Hnext]; last lia.
          exists last,(Returned (y,b)),(mid,q),(mid,q).
          split; first done. split; first done. by exists tail.
        * destruct Hrun as (-> & -> & ->).
          by exists q,(Raised (v,e)),(mid,q),(mid,q).
  Qed.

  Theorem scan_exact task : agrees task.
  Proof.
    induction task as [|why|x next IH|next IH|key keep miss IH hit IH'];
      intros us w [kw fault] steps out after Hspace; cbn [scan space] in *.
    - change (report_of Done (kw,fault)) with (@Report O problem [] (Returned tt)).
      rewrite blank. split.
      + by intros (last & -> & -> & [= -> ->]).
      + intros [-> [-> ->]]. by exists (kw,fault).
    - change (report_of (Error why) (kw,fault)) with
        (@Report O problem [] (Raised (abort (O:=O) stable why (kw,fault)).1)).
      rewrite blank. split.
      + intros (last & e & -> & -> & [H _]). split; first done. by exists e.
      + intros [-> [e [-> H]]]. by exists (kw,fault),e.
    - rewrite report_pos. by apply (temporary_exact true x next).
    - destruct us as [|a us]; simpl in Hspace; first lia.
      rewrite report_skip omit. split.
      + intros (last & tail & -> & H). exists tail. split; first done.
        apply IH; first lia. by exists last.
      + intros (tail & -> & H). apply IH in H as [last H]; last lia.
        by exists last,tail.
    - rewrite probe. cbn [controls get]. unfold read. cbn [fst snd].
      destruct (look key kw fault) as [[[[x|] rest] fresh]|] eqn:Hlook.
      + rewrite -(temporary_exact keep x hit us w (rest,fresh) steps out after IH'); first lia.
        split.
        * intros (last & reply & mid & [-> ->] & H). by exists last.
        * intros (last & H). by exists last,(Returned (Some x)),(w,(rest,fresh)).
      + rewrite -(IH us w (rest,fresh) steps out after); first lia.
        split.
        * intros (last & reply & mid & [-> ->] & H). by exists last.
        * intros (last & H). by exists last,(Returned None),(w,(rest,fresh)).
      + rewrite /rejected blank. split.
        * intros (last & reply & mid & (e & -> & H & _) & -> & -> & <-).
          split; first done. by exists e.
        * intros (-> & e & -> & H). exists (kw,fault),(Raised e),(after,(kw,fault)).
          split; last done. by exists e.
  Qed.

  Theorem scheduled_exact task us w q r after :
    space task <= length us ->
    scheduled m raise_error us (report_of task q) w r after <->
    exists last, parse lifted controls task us (w,q) r (after,last).
  Proof.
    intros Hspace. rewrite planned. split.
    - intros (steps & out & mid & H & Hfinish & ->).
      apply (scan_exact task us w q) in H as (last & Hrun); last done.
      exists last,steps,out,(mid,last). split; first done.
      split; last done. by apply complete_exact.
    - intros (last & steps & out & [mid current] & Hrun & Hfinish & ->).
      apply complete_exact in Hfinish as [Hfinish _]. exists steps,out,mid.
      split; last done. apply scan_exact; first done. by exists current.
  Qed.

  (* Point-of-use safety follows the same path as the masked schedule.
     This includes worlds reached by earlier successful converters. *)
  Variable permit : A -> O -> W -> Prop.
  Definition allowed a x (s : state) := permit a x s.1.
  Local Notation safe := (KeywordScan.safe lifted controls allowed).

  Definition safe_plan task := forall us w q,
    safe task us (w,q) <-> schedule_safe m us permit (report_of task q) w.

  Lemma safe_item (keep : bool) x task us w q :
    safe_plan task ->
    safe_temporary lifted controls allowed keep x (safe task) us (w,q) <->
    schedule_safe m us permit
      (if keep then prefix (Some x) (report_of task q) else report_of task q) w.
  Proof.
    intros IH. destruct keep; last first.
    - rewrite -(IH us w q). split; [intros H; by apply H|by intros H mid ->].
    - destruct us as [|a us]; first done.
      cbn [safe_temporary schedule_safe prefix mask select inputs writes safe_scan].
      apply and_iff_compat_l. split.
      + intros H y b mid Hv. apply (IH us mid q).
        by apply (H y b (mid,q) (mid,q)).
      + intros H y b [mid fresh] ready [Hv Heq] ->.
        simpl in Heq,Hv. subst fresh. apply (IH us mid q). by apply (H y b).
  Qed.

  Theorem safe_exact task : safe_plan task.
  Proof.
    induction task as [|why|x next IH|next IH|key keep miss IH hit IH'];
      intros us w [kw fault]; cbn [KeywordScan.safe]; try done.
    - by destruct us.
    - by destruct us.
    - rewrite report_pos. by apply (safe_item true x next).
    - destruct us as [|a us]; first done. rewrite report_skip. apply IH.
    - rewrite probe. cbn [controls get]. unfold read. cbn [fst snd].
      destruct (look key kw fault) as [[[[x|] rest] fresh]|] eqn:Hlook.
      + rewrite -(safe_item keep x hit us w (rest,fresh) IH'). split.
        * intros H. by apply (H (Some x) (w,(rest,fresh))).
        * by intros H r mid [[= ->] ->].
      + rewrite -(IH us w (rest,fresh)). split.
        * intros H. by apply (H None (w,(rest,fresh))).
        * by intros H r mid [[= ->] ->].
      + split; first by destruct us. by intros _ r mid [e [[=] _]].
  Qed.
End Lift.
