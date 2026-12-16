From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text EffectProgram ParseArgs ParseUnits
  KeywordCode KeywordScan KeywordSteps.

(* A deterministic primitive implementation. Cleanup and the release of
   an input temporary are distinct operations with independent effects. *)
Record engine (W O A Y E : Type) := Engine {
  inputs : parser W O E;
  spell : A -> text;
  fetch : text -> program W (option O) E;
  discard : O -> option E -> W -> W;
  signal : diagnostic -> W -> E * W;
  visit : A -> O -> program W (Y * bool) (option Y * E);
  cancel : A -> Y -> E -> W -> W
}.
Arguments Engine {W O A Y E} _ _ _ _ _ _ _.
Arguments inputs {W O A Y E} _.
Arguments spell {W O A Y E} _.
Arguments fetch {W O A Y E} _.
Arguments discard {W O A Y E} _.
Arguments signal {W O A Y E} _.
Arguments visit {W O A Y E} _.
Arguments cancel {W O A Y E} _.

Section Execute.
  Context {W O A Y E : Type}.
  Variable m : engine W O A Y E.
  Definition units := Units (inputs m) (spell m) (λ a x, related (visit m a x))
    (λ a y e w after, after = cancel m a y e w).
  Definition controls := Control (λ k, related (fetch m k))
    (λ x err w after, after = discard m x err w) (λ why, reported (signal m why)).

  Local Notation result := (list (progress Y) * api_result unit E * W)%type.
  Local Notation action := (list A -> W -> result).

  Definition stop (us : list A) (r : api_result unit E) (w : W) : result :=
    (unvisited us,r,w).
  Definition prefix s (r : result) : result := (s :: r.1.1,r.1.2,r.2).

  Definition item (keep : bool) x (next : action) (us : list A) w :=
    if keep then
      match us with
      | [] => stop [] (Returned tt) w
      | a::rest =>
          let acquired := visit m a x w in
          let ready := discard m x (unit_error acquired.1) acquired.2 in
          match acquired.1 with
          | Raised (written,e) => prefix (FailedAt written) (stop rest (Raised e) ready)
          | Returned (y,b) => prefix (Wrote y b) (next rest ready)
          end
      end
    else next us (discard m x None w).

  Fixpoint evaluate (task : code O) : action :=
    match task with
    | Done => λ us w, stop us (Returned tt) w
    | Error why => λ us w, stop us (Raised (signal m why w).1) (signal m why w).2
    | Positional x next => item true x (evaluate next)
    | Skip next => λ us w, match us with
      | [] => stop [] (Returned tt) w
      | _::rest => prefix Skipped (evaluate next rest w)
      end
    | Lookup key keep miss hit => λ us w, match fetch m key w with
      | (Returned (Some x),mid) => item keep x (evaluate hit) us mid
      | (Returned None,mid) => evaluate miss us mid
      | (Raised e,mid) => stop us (Raised e) mid
      end
    end.

  Fixpoint unwind us steps e w :=
    match us,steps with
    | a::rest,Wrote y true::tail => unwind rest tail e (cancel m a y e w)
    | _::rest,_::tail => unwind rest tail e w
    | _,_ => w
    end.

  Definition run task us w :=
    let r := evaluate task us w in
    (finished r.1.1 r.1.2,
      match r.1.2 with Returned _ => r.2 | Raised e => unwind us r.1.1 e r.2 end).

  (* The second premise excludes the two impossible empty-unit cases.
     KeywordCode.enough discharges it for compiled, well-shaped calls. *)
  Definition correct task := forall us w, space task <= length us ->
    let r := evaluate task us w in
    produces (scan units controls task us w) r.1.1 r.1.2 r.2.

  Lemma evaluate_item keep x task us w :
    correct task -> (if keep then S (space task) else space task) <= length us ->
    let r := item keep x (evaluate task) us w in
    produces (temporary units controls keep x (scan units controls task) us w) r.1.1 r.1.2 r.2.
  Proof.
    intros IH Hspace. destruct keep; last first.
    - eapply (discard_exact units controls x task us w (discard m x None w));
        [done|by apply IH].
    - destruct us as [|a us]; simpl in Hspace; first lia.
      rewrite /item. destruct (visit m a x w) as [[[y b]|[written e]] mid] eqn:Hv.
      + refine (convert_exact units controls a x task us w y b mid
          (discard m x None mid) _ _ _ _ _ _); [|done|apply IH; lia].
        by rewrite /units /= /related Hv.
      + refine (refused_exact units controls a x task us w written e mid
          (discard m x (Some e) mid) _ _); last done.
        by rewrite /units /= /related Hv.
  Qed.

  Theorem evaluate_correct task : correct task.
  Proof.
    induction task as [|why|x next IH|next IH|key keep miss IH hit IH'];
      intros us w Hspace; cbn [evaluate space] in *.
    - apply done_exact.
    - apply error_exact. done.
    - by apply evaluate_item.
    - destruct us as [|a us]; simpl in Hspace; first lia.
      apply skip_exact, IH. lia.
    - destruct (fetch m key w) as [[[x|]|e] mid] eqn:Hget.
      + eapply (lookup_exact units controls _ _ _ _ _ _ (Returned (Some x)) mid).
        * by rewrite /controls /= /related Hget.
        * apply evaluate_item; [done|lia].
      + eapply (lookup_exact units controls _ _ _ _ _ _ (Returned None) mid).
        * by rewrite /controls /= /related Hget.
        * apply IH. lia.
      + apply failed_lookup. by rewrite /controls /= /related Hget.
  Qed.

  Lemma unwind_exact us steps e w :
    length steps = length us ->
    fixed (reclaim units us steps e w) (unwind us steps e w).
  Proof.
    revert steps w. induction us as [|a us IH]; intros [|step steps] w Hlen;
      simpl in Hlen; try lia; first done.
    destruct step as [|written|y []]; try by apply IH; lia.
    intros after. split.
    - intros (mid & -> & Hrun). by apply IH; [lia|done].
    - intros ->. exists (cancel m a y e w). split; first done. by apply IH; [lia|done].
  Qed.

  Theorem run_exact task us w :
    space task <= length us ->
    returns (parse units controls task us w) (run task us w).1 (run task us w).2.
  Proof.
    intros Hspace. have H := evaluate_correct task us w Hspace.
    have Hlen := scan_length units controls task us w _ _ _
      (proj2 (H _ _ _) (conj eq_refl (conj eq_refl eq_refl))).
    rewrite /run. refine (parse_exact _ _ _ _ _ _ _ _ _ H _).
    destruct (evaluate task us w) as [[steps [u|e]] mid]; first done.
    by apply unwind_exact.
  Qed.

  Corollary compiled p names xs count us w :
    length names = length us ->
    let task := compile p names xs count in
    returns (parse units controls task us w) (run task us w).1 (run task us w).2.
  Proof. intros H task. apply run_exact. rewrite -H. apply enough. Qed.
End Execute.

(* With a deterministic engine the point-of-use checks can follow just
   the actual path. This includes the world after releasing each hit. *)
Section Safety.
  Context {W O A Y E : Type}.
  Variable m : engine W O A Y E.
  Variable permit : A -> O -> W -> Prop.

  Definition check_item (keep : bool) x (next : list A -> W -> Prop) us w :=
    if keep then
      match us with
      | [] => True
      | a::rest => permit a x w /\
          match visit m a x w with
          | (Returned _,mid) => next rest (discard m x None mid)
          | (Raised _,_) => True
          end
      end
    else next us (discard m x None w).

  Fixpoint checks (task : code O) us w :=
    match task with
    | Done | Error _ => True
    | Positional x next => check_item true x (checks next) us w
    | Skip next => match us with [] => True | _::rest => checks next rest w end
    | Lookup key keep miss hit =>
        match fetch m key w with
        | (Raised _,_) => True
        | (Returned None,mid) => checks miss us mid
        | (Returned (Some x),mid) => check_item keep x (checks hit) us mid
        end
    end.

  Lemma item_safe keep x task us w :
    (forall us w, safe (units m) (controls m) permit task us w <-> checks task us w) ->
    safe_temporary (units m) (controls m) permit keep x
      (safe (units m) (controls m) permit task) us w <->
    check_item keep x (checks task) us w.
  Proof.
    intros IH. destruct keep; last first.
    - split; [intros H; by apply IH,H|intros H mid ->; by apply IH].
    - destruct us as [|a rest]; first done. simpl. apply and_iff_compat_l.
      rewrite /related. destruct (visit m a x w) as [[[y b]|[written e]] mid].
      + split.
        * intros H. apply IH. by apply (H y b mid).
        * intros H u k after last [[= -> ->] ->] ->. by apply IH.
      + split; first done. by intros _ u k after last [[=] _].
  Qed.

  Theorem checks_exact task us w :
    safe (units m) (controls m) permit task us w <-> checks task us w.
  Proof.
    revert us w. induction task as [|why|x next IH|next IH|key keep miss IH hit IH'];
      intros us w; cbn [safe checks]; try done.
    - by apply item_safe.
    - destruct us; by auto.
    - rewrite /controls /= /related. destruct (fetch m key w) as [[[x|]|e] mid].
      + rewrite -(item_safe keep x _ _ _ IH'). split.
        * intros H. by apply (H (Some x) mid).
        * by intros H v last [[= ->] ->].
      + rewrite -IH. split.
        * intros H. by apply (H None mid).
        * by intros H v last [[= ->] ->].
      + split; first done. by intros _ v last [[=] _].
  Qed.
End Safety.
