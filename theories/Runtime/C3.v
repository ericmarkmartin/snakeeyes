From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import list.

(* The default class linearization. Each row is an order that the
   merged list must respect. Scanning the concatenation in order skips
   every non-head automatically because it occurs in its own tail. *)
Section Merge.
  Context `{EqDecision Id}.
  Implicit Types (rows : list (list Id)) (row order : list Id) (x : Id).

  Definition unblocked rows x := Forall (λ row, x ∉ tail row) rows.
  Definition c3_pick rows :=
    find (λ x, bool_decide (unblocked rows x)) (mjoin rows).

  Definition c3_pop x row :=
    match row with
    | [] => []
    | y :: rest => if bool_decide (x = y) then rest else row
    end.
  Definition c3_advance rows x := c3_pop x <$> rows.

  Fixpoint c3_steps (fuel : nat) rows : option (list Id) :=
    if bool_decide (mjoin rows = []) then Some [] else
    match fuel with
    | 0 => None
    | S n =>
        match c3_pick rows with
        | None => None
        | Some x => cons x <$> c3_steps n (c3_advance rows x)
        end
    end.

  Definition c3_merge rows := c3_steps (length (mjoin rows)) rows.

  Definition preserves_orders rows order :=
    forall row, row ∈ rows -> row `sublist_of` order.

  Definition common_order rows order := NoDup order /\ preserves_orders rows order.

  Lemma c3_pick_sound rows x :
    c3_pick rows = Some x -> x ∈ mjoin rows /\ unblocked rows x.
  Proof.
    unfold c3_pick. intros Hpick. apply find_some in Hpick as [Hx Hready].
    apply bool_decide_eq_true in Hready. split; [by apply list_elem_of_In|done].
  Qed.

  Lemma c3_pick_head rows x :
    c3_pick rows = Some x -> exists row, (x :: row) ∈ rows.
  Proof.
    intros Hpick. destruct (c3_pick_sound _ _ Hpick) as [Hx Hready].
    apply list_elem_of_join in Hx as ([|y row] & Hin & Hrow); first by inversion Hin.
    apply Forall_forall with (x:=y :: row) in Hready; last done.
    rewrite elem_of_cons in Hin. destruct Hin as [->|Hin]; [by exists row|contradiction].
  Qed.

  Lemma c3_pop_sublist x row : c3_pop x row `sublist_of` row.
  Proof.
    destruct row as [|y row]; first done.
    rewrite /c3_pop. case_bool_decide; [by apply sublist_cons|done].
  Qed.

  Lemma c3_advance_sublist rows x : mjoin (c3_advance rows x) `sublist_of` mjoin rows.
  Proof.
    induction rows as [|row rows IH]; first done.
    apply sublist_app; [by apply c3_pop_sublist|done].
  Qed.

  Lemma c3_excludes rows x :
    unblocked rows x -> x ∉ mjoin (c3_advance rows x).
  Proof.
    intros Hready Hin. apply list_elem_of_join in Hin as (row & Hx & Hrow).
    apply list_elem_of_fmap in Hrow as (before & -> & Hbefore).
    apply Forall_forall with (x:=before) in Hready; last done.
    destruct before as [|y rest]; first by inversion Hx.
    rewrite /c3_pop in Hx. case_bool_decide; first contradiction.
    by apply elem_of_cons in Hx as [|].
  Qed.

  Lemma same_length_sublist row order :
    row `sublist_of` order -> length row = length order -> row = order.
  Proof.
    induction 1 as [|x row order Hsub IH|x row order Hsub IH]; simpl; intros Hlen.
    - done.
    - f_equal. apply IH. lia.
    - apply sublist_length in Hsub. lia.
  Qed.

  Lemma c3_progress rows x :
    c3_pick rows = Some x -> length (mjoin (c3_advance rows x)) < length (mjoin rows).
  Proof.
    intros Hpick. destruct (c3_pick_sound _ _ Hpick) as [Hx Hready].
    have Hsub := c3_advance_sublist rows x. have Hle := sublist_length _ _ Hsub.
    apply Nat.lt_eq_cases in Hle as [Hlt|Heq]; first done.
    apply (same_length_sublist _ _ Hsub) in Heq.
    exfalso. apply (c3_excludes _ _ Hready). by rewrite Heq.
  Qed.

  Lemma pop_preserves_orders rows x order :
    preserves_orders rows order -> preserves_orders (c3_advance rows x) order.
  Proof.
    intros Horder row Hrow. apply list_elem_of_fmap in Hrow as (before & -> & Hbefore).
    transitivity before; [by apply c3_pop_sublist|by apply Horder].
  Qed.

  Lemma prepend_preserves_orders rows x order :
    preserves_orders (c3_advance rows x) order -> preserves_orders rows (x :: order).
  Proof.
    intros Horder row Hrow.
    have Hsub : c3_pop x row `sublist_of` order.
    { apply Horder. apply list_elem_of_fmap. by exists row. }
    destruct row as [|y row]; first by apply sublist_nil_l.
    rewrite /c3_pop in Hsub. case_bool_decide as Heq.
    - subst y. by apply sublist_skip.
    - by apply sublist_cons.
  Qed.

  Lemma empty_orders rows : mjoin rows = [] -> preserves_orders rows [].
  Proof.
    intros Hempty row Hrow. apply sublist_nil_r. apply join_nil_1 in Hempty.
    apply Forall_forall with (x:=row) in Hempty; done.
  Qed.

  Lemma c3_steps_sound fuel rows order :
    c3_steps fuel rows = Some order ->
    common_order rows order /\ (forall y, y ∈ order -> y ∈ mjoin rows).
  Proof.
    induction fuel as [|fuel IH] in rows, order |- *; cbn [c3_steps];
      case_bool_decide as Hdone.
    1,3: intros [= <-]; split; [split; [constructor|by apply empty_orders]|
      intros y Hy; by inversion Hy].
    - discriminate.
    - destruct (c3_pick rows) as [x|] eqn:Hpick; last done.
      destruct (c3_steps fuel (c3_advance rows x)) as [rest|] eqn:Hmerge; last done.
      intros [= <-]. destruct (IH _ _ Hmerge) as [[Hdup Horders] Hcover].
      destruct (c3_pick_sound _ _ Hpick) as [Hx Hready]. split.
      + split; last by apply prepend_preserves_orders.
        constructor; last done. intros Hx'. exact (c3_excludes _ _ Hready (Hcover _ Hx')).
      + intros y Hy. apply elem_of_cons in Hy as [->|Hy]; first done.
        eapply elem_of_sublist; [by apply Hcover|by apply c3_advance_sublist].
  Qed.

  Theorem c3_sound rows order :
    c3_merge rows = Some order ->
    common_order rows order /\ (forall y, y ∈ order <-> y ∈ mjoin rows).
  Proof.
    intros H. destruct (c3_steps_sound _ _ _ H) as [Hcommon Hcover].
    split; first done. intros y. split; first by apply Hcover.
    intros Hy. apply list_elem_of_join in Hy as (row & Hy & Hrow).
    eapply elem_of_sublist; [exact Hy|by apply (proj2 Hcommon)].
  Qed.

  (* The first element of any duplicate-free common order cannot
     occur in a row's tail. If it occurs anywhere at all, some head
     must be admissible. *)
  Lemma first_unblocked rows x order :
    common_order rows (x :: order) -> unblocked rows x.
  Proof.
    intros [Hdup Horder]. apply NoDup_cons in Hdup as [Hnot _].
    apply Forall_forall. intros row Hrow Hin. apply Hnot.
    specialize (Horder row Hrow). apply sublist_cons_r in Horder as [Hsub|(rest & -> & Hsub)].
    - eapply elem_of_sublist; last exact Hsub.
      destruct row as [|y rest]; [done|by right].
    - by eapply elem_of_sublist.
  Qed.

  Lemma c3_pick_complete rows order :
    mjoin rows ≠ [] -> common_order rows order -> exists x, c3_pick rows = Some x.
  Proof.
    intros Hnonempty. induction order as [|x order IH]; intros Hcommon.
    - exfalso. apply Hnonempty, join_nil_2, Forall_forall.
      intros row Hrow. apply sublist_nil_r. by apply (proj2 Hcommon).
    - destruct (decide (x ∈ mjoin rows)) as [Hin|Hout].
      + destruct (c3_pick rows) as [z|] eqn:Hpick; first by exists z.
        exfalso. have Hready := first_unblocked _ _ _ Hcommon.
        apply list_elem_of_In in Hin. unfold c3_pick in Hpick.
        apply (find_none _ _ Hpick) in Hin. by rewrite bool_decide_true in Hin.
      + apply IH. destruct Hcommon as [Hdup Horder]. split.
        * by apply NoDup_cons in Hdup as [_ Hdup].
        * intros row Hrow. specialize (Horder row Hrow).
          apply sublist_cons_r in Horder as [Hsub|(rest & -> & Hsub)]; first done.
          exfalso. apply Hout, list_elem_of_join. exists (x :: rest). split; [by left|done].
  Qed.

  Lemma c3_steps_complete fuel rows order :
    length (mjoin rows) ≤ fuel -> common_order rows order ->
    exists merged, c3_steps fuel rows = Some merged.
  Proof.
    induction fuel as [|fuel IH] in rows |- *; intros Hlen Hcommon; cbn [c3_steps];
      case_bool_decide as Hempty.
    1,3: by exists [].
    - destruct (mjoin rows); [done|simpl in Hlen; lia].
    - destruct (c3_pick_complete _ _ Hempty Hcommon) as [x Hx].
      have Hlt := c3_progress _ _ Hx.
      destruct (IH (c3_advance rows x)) as [merged Hresult]; first lia.
      { split; [exact (proj1 Hcommon)|apply pop_preserves_orders; exact (proj2 Hcommon)]. }
      exists (x :: merged). by rewrite Hx Hresult.
  Qed.

  Theorem c3_complete rows order :
    common_order rows order -> exists merged, c3_merge rows = Some merged.
  Proof. intros Horder. by eapply c3_steps_complete. Qed.

  Theorem c3_conflict rows :
    c3_merge rows = None <-> ~exists order, common_order rows order.
  Proof.
    split.
    - intros Hbad (order & Horder). destruct (c3_complete _ _ Horder). congruence.
    - intros Hbad. destruct (c3_merge rows) as [order|] eqn:Hmerge; last done.
      exfalso. apply Hbad. exists order. exact (proj1 (c3_sound _ _ Hmerge)).
  Qed.
End Merge.

(* The supplied suffixes are the effective orders of existing classes.
   A binding can supply a custom metaclass order for any parent. *)
Section Parents.
  Context `{EqDecision Id}.
  Variable suffix : Id -> list Id.
  Implicit Types (bases order : list Id) (b : Id).

  Definition base_orders bases :=
    ((λ b, b :: suffix b) <$> bases) ++ [bases].
  Definition c3_tail bases := c3_merge (base_orders bases).

  Lemma c3_preserves_bases bases order :
    c3_tail bases = Some order -> bases `sublist_of` order.
  Proof.
    intros Horder. destruct (c3_sound _ _ Horder) as [[_ Hp] _].
    apply Hp. rewrite /base_orders elem_of_app. right. by apply list_elem_of_singleton.
  Qed.

  Lemma c3_preserves_parent bases order b :
    c3_tail bases = Some order -> b ∈ bases -> (b :: suffix b) `sublist_of` order.
  Proof.
    intros Horder Hb. destruct (c3_sound _ _ Horder) as [[_ Hp] _].
    apply Hp. rewrite /base_orders elem_of_app. left. apply list_elem_of_fmap. by exists b.
  Qed.

  Lemma c3_members bases order y :
    c3_tail bases = Some order ->
    (y ∈ order <-> exists b, b ∈ bases /\ y ∈ (b :: suffix b)).
  Proof.
    intros Horder. destruct (c3_sound _ _ Horder) as [_ Hmembers]. split.
    - rewrite Hmembers list_elem_of_join. intros (row & Hy & Hrow).
      rewrite /base_orders elem_of_app in Hrow. destruct Hrow as [Hrow|Hrow].
      + apply list_elem_of_fmap in Hrow as (b & -> & Hb). by exists b.
      + apply list_elem_of_singleton in Hrow as ->. exists y. split; [done|by left].
    - intros (b & Hb & Hy). exact (elem_of_sublist _ _ _ Hy (c3_preserves_parent _ _ _ Horder Hb)).
  Qed.

  Lemma c3_unique_bases bases order :
    c3_tail bases = Some order -> NoDup bases.
  Proof.
    intros Horder. eapply sublist_NoDup; last exact (c3_preserves_bases _ _ Horder).
    exact (proj1 (proj1 (c3_sound _ _ Horder))).
  Qed.

  Lemma c3_rejects_duplicates bases : ~NoDup bases -> c3_tail bases = None.
  Proof.
    intros Hdup. destruct (c3_tail bases) as [order|] eqn:Hmerge; last done.
    exfalso. apply Hdup. by eapply c3_unique_bases.
  Qed.
End Parents.

Lemma c3_tail_agree `{EqDecision Id} (left right : Id -> list Id) bases :
  (forall b, b ∈ bases -> left b = right b) ->
  c3_tail left bases = c3_tail right bases.
Proof.
  intros Hsame. unfold c3_tail, base_orders. do 2 f_equal.
  apply list_fmap_ext. intros i b Hb. f_equal. apply Hsame. by eapply list_elem_of_lookup_2.
Qed.

Example c3_diamond : c3_tail (λ _ : nat, [0]) [1;2] = Some [1;2;0].
Proof. done. Qed.

(* Earlier rows break ties. Class 3 comes before the second parent 2
   because nothing requires 2 to precede 3. Class 4 must wait for 2. *)
Example c3_local_priority :
  c3_tail (λ b, if Nat.eqb b 1 then [3;4;0] else [4;5;0]) [1;2] = Some [1;3;2;4;5;0].
Proof. done. Qed.

Example c3_inconsistent_parents :
  c3_tail (λ b, if Nat.eqb b 1 then [3;4;0] else [4;3;0]) [1;2] = None.
Proof. done. Qed.
