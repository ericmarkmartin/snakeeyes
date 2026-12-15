From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ParseArgs ParseUnits.

(* Mixed positional formats still use one scan, one arity check and
   one cleanup queue. A unit and its output keep the same tag. *)
Definition inject {Y Z E} (f : Y -> Z) (r : unit_result Y E) : unit_result Z E :=
  match r with
  | Returned (y,b) => Returned (f y,b)
  | Raised (partial,e) => Raised (f <$> partial,e)
  end.

Definition map_progress {Y Z} (f : Y -> Z) (p : progress Y) :=
  match p with
  | Skipped => Skipped
  | Wrote y flag => Wrote (f y) flag
  | FailedAt partial => FailedAt (f <$> partial)
  end.

Definition map_cell {Y Z} (f : Y -> Z) (s : cell_state Y) :=
  match s with
  | Unchanged => Unchanged
  | Refused => Refused
  | Stored y => Stored (f y)
  | Disposed y => Disposed (f y)
  end.

Definition map_answer {Y Z E} (f : Y -> Z) (r : answer Y E) :=
  Answer (map_cell f <$> outputs r) (outcome r).

Lemma map_finished {Y Z E} (f : Y -> Z) ps (r : api_result unit E) :
  map_answer f (finished ps r) = finished (map_progress f <$> ps) r.
Proof.
  rewrite /map_answer /finished /= -!list_fmap_compose.
  f_equal. apply list_fmap_ext. intros i [|[y|]|y []] _; by destruct r.
Qed.

Definition requirements {W O A B} (l : A -> O -> W -> Prop)
    (r : B -> O -> W -> Prop) (k : A + B) :=
  match k with inl a => l a | inr b => r b end.

Section Mix.
  Context {W O A B Y Z E : Type}.
  Variable left : unit_model W O A Y E.
  Variable right : unit_model W O B Z E.

  Definition spell (a : A + B) :=
    match a with inl x => spelling left x | inr x => spelling right x end.

  Definition step (a : A + B) x w (out : unit_result (Y + Z) E) after :=
    match a with
    | inl k => exists r, advance left k x w r after /\ out = inject inl r
    | inr k => exists r, advance right k x w r after /\ out = inject inr r
    end.

  Definition cleanup (a : A + B) (v : Y + Z) :=
    match a,v with
    | inl k,inl y => dispose left k y
    | inr k,inr z => dispose right k z
    | _,_ => λ _ _ _, False
    end.

  Definition choice := Units (arguments left) spell step cleanup.

  Lemma left_step a x w out after :
    advance choice (inl a) x w out after <->
    exists r, advance left a x w r after /\ out = inject inl r.
  Proof. done. Qed.

  Lemma right_step a x w out after :
    advance choice (inr a) x w out after <->
    exists r, advance right a x w r after /\ out = inject inr r.
  Proof. done. Qed.

  Lemma left_safe l r a us x xs w :
    safe_scan choice (requirements l r) (inl a::us) (x::xs) w <->
    l a x w /\ forall y b mid, advance left a x w (Returned (y,b)) mid ->
      safe_scan choice (requirements l r) us xs mid.
  Proof.
    split; intros [Ha H]; split; try exact Ha.
    - intros y b mid Hstep. apply (H (inl y) b mid). apply left_step.
      by exists (Returned (y,b)).
    - intros y b mid Hstep. apply left_step in Hstep as ([[v flag]|[partial e]] & Hv & He); last discriminate.
      exact (H v flag mid Hv).
  Qed.

  Lemma right_safe l r a us x xs w :
    safe_scan choice (requirements l r) (inr a::us) (x::xs) w <->
    r a x w /\ forall y b mid, advance right a x w (Returned (y,b)) mid ->
      safe_scan choice (requirements l r) us xs mid.
  Proof.
    split; intros [Ha H]; split; try exact Ha.
    - intros y b mid Hstep. apply (H (inr y) b mid). apply right_step.
      by exists (Returned (y,b)).
    - intros y b mid Hstep. apply right_step in Hstep as ([[v flag]|[partial e]] & Hv & He); last discriminate.
      exact (H v flag mid Hv).
  Qed.
End Mix.

(* Preserve and reflect complete traces of either unmixed family.
   The tuple check is selected once by the outer model. *)
Section Embedding.
  Context {W O A B Y Z E : Type}.
  Variable source : unit_model W O A Y E.
  Variable target : unit_model W O B Z E.
  Variable tag : A -> B.
  Variable lift : Y -> Z.
  Hypothesis Hstep : forall a x w out after,
    advance target (tag a) x w out after <->
      exists r, advance source a x w r after /\ out = inject lift r.
  Hypothesis Hdrop : forall a y e w after,
    dispose target (tag a) (lift y) e w after <-> dispose source a y e w after.

  Lemma skip_map n :
    map_progress lift <$> repeat (@Skipped Y) n = repeat Skipped n.
  Proof. by induction n; simpl; [done|f_equal]. Qed.

  Lemma scan_embedding us xs w steps out after :
    scan target (tag <$> us) xs w steps out after <->
    exists prior, scan source us xs w prior out after /\ steps = map_progress lift <$> prior.
  Proof.
    split.
    - revert xs w steps out after.
      induction us as [|a us IH]; intros xs w steps out after Hrun.
      { inversion Hrun; subst. exists []. split; [constructor|done]. }
      inversion Hrun as [|? ? ? ? ? ? ? ? H|? ? ? ? ? v b mid rest ? ? H Htail]; subst.
      + exists (repeat Skipped (length (a::us))). split; first constructor.
        by rewrite skip_map length_fmap.
      + apply Hstep in H as ([[y k]|[partial e']] & H & He); first discriminate.
        injection He as -> ->. exists (FailedAt partial :: repeat Skipped (length us)).
        split; first by constructor. by rewrite fmap_cons skip_map length_fmap.
      + apply Hstep in H as ([[y k]|[partial e']] & H & He); last discriminate.
        injection He as -> ->. apply IH in Htail as (prior & Htail & ->).
        exists (Wrote y k::prior). split; first by econstructor; eauto. done.
    - intros (prior & Hrun & ->). induction Hrun.
      + rewrite skip_map -(length_fmap tag us). constructor.
      + rewrite !fmap_cons skip_map -(length_fmap tag us). constructor.
        apply Hstep. by exists (Raised (written,e)).
      + econstructor 3; [apply Hstep; exists (Returned (y,b)); split; [exact H|done]|done].
  Qed.

  Lemma reclaim_embedding us prior e w after :
    reclaim target (tag <$> us) (map_progress lift <$> prior) e w after <->
    reclaim source us prior e w after.
  Proof.
    revert prior w. induction us as [|a us IH]; intros [|p prior] w; simpl; try done.
    destruct p as [|partial|y []]; try apply IH.
    split; intros (mid & H & Hrest); exists mid; split; [by apply Hdrop|by apply IH|by apply Hdrop|by apply IH].
  Qed.

  Lemma conversion_embedding us xs w r after :
    convert_all target (tag <$> us) xs w r after <->
    exists old, convert_all source us xs w old after /\ r = map_answer lift old.
  Proof.
    split.
    - intros (steps & out & mid & Hscan & Hdone & ->).
      apply scan_embedding in Hscan as (prior & Hscan & ->).
      exists (finished prior out). split; last by rewrite map_finished.
      exists prior,out,mid. split; first done. split; last done.
      destruct out; first done. by apply reclaim_embedding.
    - intros (old & (steps & out & mid & Hscan & Hdone & ->) & ->).
      exists (map_progress lift <$> steps),out,mid. split.
      + apply scan_embedding. by exists steps.
      + split; last by rewrite map_finished. destruct out; first done. by apply reclaim_embedding.
  Qed.
End Embedding.

Section Unmixed.
  Context {W O A B Y Z E : Type}.
  Variable l : unit_model W O A Y E.
  Variable r : unit_model W O B Z E.

  Lemma all_left us xs w out after :
    convert_all (choice l r) (inl <$> us) xs w out after <->
    exists old, convert_all l us xs w old after /\ out = map_answer inl old.
  Proof. apply (conversion_embedding l (choice l r) inl inl (left_step l r)). done. Qed.

  Lemma all_right us xs w out after :
    convert_all (choice l r) (inr <$> us) xs w out after <->
    exists old, convert_all r us xs w old after /\ out = map_answer inr old.
  Proof. apply (conversion_embedding r (choice l r) inr inr (right_step l r)). done. Qed.
End Unmixed.
