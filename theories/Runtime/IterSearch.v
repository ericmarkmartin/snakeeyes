From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Search Calls Iteration IteratorDispatch.
Local Open Scope Z_scope.

Section Scan.
  Context {W O C E : Type}.
  Variable limit : Z.
  Variable m : search_model W O C E.

  (* This branch is also used by the Python membership slot if its
     second lookup no longer finds a descriptor. It must not dispatch
     straight back to that same slot. *)
  Definition iter_search op x key :=
    chain (start_search m x) (λ it, scan limit m op it key 0).

  Definition membership_result (b : bool) := if b then 1 else 0.
  Definition member_call x key :=
    chain (invoke_contains m x key) (λ b, succeed (membership_result b)).

  Lemma dispatch_search op x key w out after :
    search_call limit m op x key w out after <->
    if use_contains m op w x then member_call x key w out after
    else iter_search op x key w out after.
  Proof.
    split.
    - intros H. destruct H as [b final Hslot Hrun|e final Hslot Hrun
        |e final Hslot Hrun|it mid r final Hslot Hrun Hscan]; rewrite Hslot.
      + exists (Returned b), final. done.
      + exists (Raised e), final. done.
      + exists (Raised e), final. done.
      + exists (Returned it), mid. done.
    - destruct (use_contains m op w x) eqn:Hslot.
      + intros ([b|e] & mid & Hrun & [-> ->]).
        * by apply Membership.
        * by apply MembershipError.
      + intros ([it|e] & mid & Hrun & Hrest).
        * eapply Iterate; eassumption.
        * destruct Hrest as [-> ->]. by apply AcquireError.
  Qed.

  Definition iter_contains x key :=
    chain (iter_search Contains x key) (λ n, succeed (n =? 1)).

  (* Only the iterator, comparison, failure and release operations
     occur inside a scan. The membership slot can be supplied later. *)
  Definition with_membership (has : W -> O -> bool) (invoke : O -> O -> effect W bool E)
      : search_model W O C E :=
    {| start_search := start_search m;
       next_comparison := next_comparison m;
       search_failure := search_failure m;
       release_cursor := release_cursor m;
       contains_slot := has;
       invoke_contains := invoke |}.

  Lemma iter_with_membership has invoke op x key w out after :
    iter_search op x key w out after <->
    chain (start_search m x)
      (λ it, scan limit (with_membership has invoke) op it key 0) w out after.
  Proof.
    split; intros ([it|e] & mid & Hstart & Hscan).
    - exists (Returned it), mid. split; first done.
      remember 0 as n. clear Heqn Hstart. induction Hscan.
      + eapply ScanMore; eassumption.
      + eapply ScanDone; eassumption.
      + eapply ScanReject; eassumption.
      + eapply ScanError; eassumption.
    - by exists (Raised e), mid.
    - exists (Returned it), mid. split; first done.
      remember 0 as n. clear Heqn Hstart. induction Hscan.
      + eapply ScanMore; eassumption.
      + eapply ScanDone; eassumption.
      + eapply ScanReject; eassumption.
      + eapply ScanError; eassumption.
    - by exists (Raised e), mid.
  Qed.
End Scan.

Record search_protocol (W O S E : Type) := {
  search_iterators : iteration_protocol W O S E;
  advance_search : O -> effect W (option O) E;
  search_stop : E -> bool;
  clear_stop : E -> W -> W -> Prop;
  search_comparison : comparison_model W O E;
  search_type_error : E -> bool;
  not_iterable : O -> E -> W -> E -> W -> Prop;
  scan_error : search_error -> W -> E -> W -> Prop;
  release_item : O -> option E -> W -> W -> Prop
}.
Arguments search_iterators {W O S E} _.
Arguments advance_search {W O S E} _.
Arguments search_stop {W O S E} _.
Arguments clear_stop {W O S E} _.
Arguments search_comparison {W O S E} _.
Arguments search_type_error {W O S E} _.
Arguments not_iterable {W O S E} _.
Arguments scan_error {W O S E} _.
Arguments release_item {W O S E} _.

Section Steps.
  Context {W O S E : Type}.
  Variable p : search_protocol W O S E.
  Local Notation get := (get_iterator (search_iterators p) Synchronous).
  Local Notation cmp := (compare_bool (search_comparison p) Equal).
  Local Notation release := (release_item p).

  Definition diagnose_iter x (result : api_result O E) : effect W O E :=
    match result with
    | Returned it => succeed it
    | Raised e => if search_type_error p e then reject (not_iterable p x e)
                  else λ w out after, out = Raised e /\ after = w
    end.

  Definition acquire_iter x : effect W O E := λ w out after,
    exists raw mid, get x w raw mid /\ diagnose_iter x raw mid out after.

  Lemma acquired x w it after :
    acquire_iter x w (Returned it) after <-> get x w (Returned it) after.
  Proof.
    split; last by intros Hget; exists (Returned it), after.
    intros ([v|e] & mid & Hget & Hstep).
    - destruct Hstep as [He ->]. by injection He as ->.
    - rewrite /diagnose_iter in Hstep. destruct (search_type_error p e);
        [destruct Hstep as (err & He & _)|destruct Hstep as [He _]]; discriminate.
  Qed.

  Lemma acquire_error x w e after :
    acquire_iter x w (Raised e) after <->
    (get x w (Raised e) after /\ search_type_error p e = false) \/
    (exists original mid, get x w (Raised original) mid /\
      search_type_error p original = true /\ not_iterable p x original mid e after).
  Proof.
    split.
    - intros ([v|original] & mid & Hget & Hstep).
      + destruct Hstep as [He _]. discriminate.
      + rewrite /diagnose_iter in Hstep. destruct (search_type_error p original) eqn:Htype.
        * destruct Hstep as (err & He & Hfail). injection He as <-.
          right. by exists original, mid.
        * destruct Hstep as [He ->]. injection He as <-. by left.
    - intros [[Hget Htype]|(original & mid & Hget & Htype & Hfail)].
      + exists (Raised e), after. split; first done. by rewrite /diagnose_iter Htype.
      + exists (Raised original), mid. split; first done.
        rewrite /diagnose_iter Htype. by exists e.
  Qed.

  Definition search_next := iterator_next (advance_search p) (search_stop p) (clear_stop p).

  Definition compare_item key (maybe : option O) : effect W (option bool) E :=
    match maybe with
    | None => succeed None
    | Some item => cleanup release item (chain (cmp item key) (λ b, succeed (Some b)))
    end.

  Definition search_step it key := chain (search_next it) (compare_item key).

  Definition iterator_search : search_model W O O E :=
    {| start_search := acquire_iter;
       next_comparison := search_step;
       search_failure := scan_error p;
       release_cursor := release_iterator (search_iterators p);
       contains_slot := λ _ _, false;
       invoke_contains := λ _ _ _ _ _, False |}.

  Lemma acquisition_at x w it after :
    effect_at (get x) w (Returned it) after ->
    effect_at (acquire_iter x) w (Returned it) after.
  Proof.
    intros Hget out final. split.
    - intros (raw & mid & Hraw & Hstep). apply Hget in Hraw as [-> ->]. exact Hstep.
    - intros [-> ->]. exists (Returned it), after. split; last done. by apply Hget.
  Qed.

  Lemma compare_at key item w b mid after :
    effect_at (cmp item key) w (Returned b) mid ->
    (forall final, release item None mid final <-> final = after) ->
    effect_at (compare_item key (Some item)) w (Returned (Some b)) after.
  Proof.
    intros Hcmp Hdrop. apply (cleanup_at _ _ _ _ _ mid); last done.
    by eapply chain_success_at; [exact Hcmp|intros out final].
  Qed.

  Lemma identical_item key item w after :
    identical (search_comparison p) item key = true ->
    (forall final, release item None w final <-> final = after) ->
    effect_at (compare_item key (Some item)) w (Returned (Some true)) after.
  Proof.
    intros Hsame Hdrop. apply (compare_at _ _ _ _ w); last done.
    intros out final. by rewrite /compare_bool /identity_result Hsame.
  Qed.

  Lemma comparison_error key item w e after :
    compare_item key (Some item) w (Raised e) after <->
    exists mid, cmp item key w (Raised e) mid /\ release item (Some e) mid after.
  Proof.
    split.
    - intros (mid & Hcall & Hdrop). apply chain_raised in Hcall.
      destruct Hcall as [Hcmp|(b & first & _ & He & _)]; last discriminate.
      by exists mid.
    - intros (mid & Hcmp & Hdrop). exists mid. split; last done. apply chain_raised. by left.
  Qed.
End Steps.

Section Trace.
  Context {W O C E : Type}.
  Variable limit : Z.
  Variable m : search_model W O C E.
  Variable op : search_op.
  Variable it : C.
  Variable key : O.

  (* Unfold only a known transition. Remaining observations and final
     release are interpreted at the resulting world, even on failure. *)
  Definition finish_scan n (step : api_result (option bool) E) : effect W Z E :=
    match step with
    | Raised e => λ w out after, out = Raised e /\ release_cursor m it (Some e) w after
    | Returned obs => match decide_search limit op n obs with
      | Continue k => scan limit m op it key k
      | Answer r => λ w out after, out = Returned r /\ release_cursor m it None w after
      | Reject why => cleanup (release_cursor m) it (reject (search_failure m why))
      end
    end.

  Lemma scan_at n w step mid :
    effect_at (next_comparison m it key) w step mid ->
    forall out after, scan limit m op it key n w out after <-> finish_scan n step mid out after.
  Proof.
    intros Hstep out after. split.
    - intros Hscan. inversion Hscan; subst;
        match goal with
        | H : next_comparison m it key w _ _ |- _ => apply Hstep in H as [<- ->]
        end; rewrite /finish_scan; try match goal with
        | H : decide_search _ _ _ _ = _ |- _ => rewrite H
        end; try done.
      match goal with
      | H : search_failure _ _ _ ?e ?first |- _ =>
        exists first; split; [by exists e|done]
      end.
    - rewrite /finish_scan. destruct step as [obs|e].
      + destruct (decide_search limit op n obs) as [k|r|why] eqn:Hdecision.
        * intros Htail. eapply ScanMore; [by apply Hstep|exact Hdecision|done].
        * intros [-> Hdrop]. eapply ScanDone; [by apply Hstep|exact Hdecision|done].
        * intros (first & (e & -> & Hfail) & Hdrop).
          eapply ScanReject; [by apply Hstep|exact Hdecision|exact Hfail|done].
      + intros [-> Hdrop]. eapply ScanError; [by apply Hstep|done].
  Qed.
End Trace.


Section Singleton.
  Context {W O S E : Type}.
  Variable p : search_protocol W O S E.
  Local Notation m := (iterator_search p).
  Local Notation get := (get_iterator (search_iterators p) Synchronous).

  (* No equality callback is needed for the same object. The temporary
     item is still released before asking the iterator for its end. *)
  Lemma count_singleton limit x key w it acquired first dropped exhausted after :
    0 < limit ->
    effect_at (get x) w (Returned it) acquired ->
    effect_at (search_next p it) acquired (Returned (Some key)) first ->
    identical (search_comparison p) key key = true ->
    (forall next, release_item p key None first next <-> next = dropped) ->
    effect_at (search_next p it) dropped (Returned None) exhausted ->
    (forall next, release_iterator (search_iterators p) it None exhausted next <-> next = after) ->
    effect_at (iter_search limit m Count x key) w (Returned 1) after.
  Proof.
    intros Hlimit Hget Hitem Hsame Hdrop Hend Hrelease.
    have Hfirst : effect_at (next_comparison m it key) acquired (Returned (Some true)) dropped.
    { apply (chain_success_at _ _ (Some key) _ first); first done.
      by apply identical_item. }
    have Hlast : effect_at (next_comparison m it key) dropped (Returned None) exhausted.
    { apply (chain_success_at _ _ None _ exhausted); first done. by intros. }
    apply (chain_success_at _ _ it w acquired); first by apply acquisition_at.
    intros out final. rewrite (scan_at limit m Count it key 0 _ _ _ Hfirst).
    rewrite /finish_scan /decide_search (proj2 (Z.ltb_lt _ _) Hlimit).
    change (scan limit m Count it key 1 dropped out final <-> out = Returned 1 /\ final = after).
    rewrite (scan_at limit m Count it key 1 _ _ _ Hlast).
    change (out = Returned 1 /\ release_iterator (search_iterators p) it None exhausted final <-> out = Returned 1 /\ final = after).
    by rewrite Hrelease.
  Qed.
End Singleton.
