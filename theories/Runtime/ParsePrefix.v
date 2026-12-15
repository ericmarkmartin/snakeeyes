From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseUnits ParseSimple ParseChoice.

(* A non-registering unit contributes a write that survives every
   subsequent rollback. The remaining units use their own semantics. *)
Section Prefix.
  Context {W O A Y B Z E : Type}.
  Variable args : parser W O E.
  Variable spell : A -> text.
  Variable step : A -> O -> effect W Y E.
  Variable rest : unit_model W O B Z E.
  Local Notation first := (simple args spell step).
  Local Notation model := (choice first rest).

  Lemma skip_reclaim_all us e w after :
    reclaim model us (repeat Skipped (length us)) e w after <-> after = w.
  Proof. by induction us. Qed.

  Theorem prepend a us x xs w r after :
    convert_all model (inl a :: (inr <$> us)) (x::xs) w r after <->
      (exists e, step a x w (Raised e) after /\ r = stopped (length us) e) \/
      exists y mid tail, step a x w (Returned y) mid /\
        convert_all rest us xs mid tail after /\
        r = prefix (inl y) (map_answer inr tail).
  Proof.
    split.
    - intros (steps & out & ready & Hscan & Hfinish & ->).
      inversion Hscan as [|? ? ? ? ? ? ? ? H|? ? ? ? ? ? ? mid trace ? ? H Hrest]; subst;
        apply left_step in H as (u & ([v|err] & -> & Ha) & He); try discriminate.
      + injection He as -> ->. left. exists err.
        apply skip_reclaim_all in Hfinish. subst.
        by rewrite /finished fmap_cons skipped length_fmap.
      + injection He as -> ->.
        have Htail : convert_all model (inr <$> us) xs mid (finished trace out) after.
        { exists trace,out,ready. split; first done. split; last done. by destruct out. }
        apply all_right in Htail as (tail & Htail & Heq).
        right. exists v,mid,tail. by rewrite finished_cons Heq.
    - intros [(e & Hfail & ->)|(y & mid & tail & Ha & Htail & ->)].
      + exists (FailedAt None :: repeat Skipped (length (inr <$> us : list (A + B)))),
          (Raised e),after. split.
        * constructor. apply left_step. exists (keep (Raised e)). split; last done.
          by exists (Raised e).
        * split; first by apply skip_reclaim_all.
          by rewrite /finished fmap_cons skipped length_fmap.
      + have H : convert_all model (inr <$> us) xs mid (map_answer inr tail) after.
        { apply all_right. by exists tail. }
        destruct H as (steps & out & ready & Hscan & Hfinish & Heq).
        exists (Wrote (inl y) false::steps),out,ready. split.
        * econstructor 3; last exact Hscan. apply left_step.
          exists (keep (Returned y)). split; last done. by exists (Returned y).
        * split; first by destruct out. by rewrite finished_cons Heq.
  Qed.

  Lemma safe_tail pl pr us xs w :
    safe_scan model (requirements pl pr) (inr <$> us) xs w <->
    safe_scan rest pr us xs w.
  Proof.
    revert xs w. induction us as [|a us IH]; intros [|x xs] w; try done.
    rewrite fmap_cons right_safe. split; intros [H1 H2]; split; try exact H1;
      intros z b mid Hz; by apply IH, (H2 z b).
  Qed.

  Lemma safe_prepend pr a us x xs w :
    safe_scan model (requirements (λ _ _ _, True) pr) (inl a :: (inr <$> us)) (x::xs) w <->
    forall y mid, step a x w (Returned y) mid -> safe_scan rest pr us xs mid.
  Proof.
    rewrite left_safe. split.
    - intros [_ H] y mid Hy. apply (proj1 (safe_tail (λ _ _ _, True) pr us xs mid)).
      apply (H y false mid). by exists (Returned y).
    - intros H. split; first done. intros y b mid ([v|e] & He & Ha); last discriminate.
      apply safe_tail. by apply (H v mid).
  Qed.
End Prefix.
