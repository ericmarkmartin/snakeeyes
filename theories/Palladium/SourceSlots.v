From Stdlib Require Import ssreflect.
From stdpp Require Import list numbers.
From SnakeEyes.Runtime Require Import Text CodeNames.
From SnakeEyes.Palladium Require Import Lowering Expression ExpressionFields.

(* A frontend can provide just the spelling of an identifier when all
   its matching slots refer to the same string object. If two distinct
   objects have the same spelling, it can supply the intended identity.
   This is a policy for choosing a slot. Existing indexed programs are
   still free to select any slot explicitly. *)
Section Names.
  Context `{EqDecision Id}.
  Variable table : pools Id.
  Variable key : text.
  Variable expected : option Id.
  Local Notation entries := (name_literals table).

  Definition matches_literal (p : Id * text) :=
    p.2 = key ∧ (expected = None ∨ expected = Some p.1).
  Local Instance matches_dec p : Decision (matches_literal p).
  Proof. unfold matches_literal. apply _. Defined.

  Definition same_literal (x : Id) :=
    Forall (λ p, matches_literal p -> p.1 = x) entries.

  Definition literal_slot :=
    match list_find matches_literal entries with
    | None => None
    | Some (i,(x,_)) =>
        if bool_decide (Forall (λ p, matches_literal p -> p.1 = x) entries)
        then Some i else None
    end.

  Definition identifies_literal (x : Id) :=
    (x,key) ∈ entries ∧ (expected = None ∨ expected = Some x) ∧ same_literal x.

  Lemma literal_selected i :
    literal_slot = Some i ->
    ∃ x, name_at entries i = Some (x,key) ∧ identifies_literal x.
  Proof.
    unfold literal_slot. destruct (list_find _ _) as [[j [x k]]|] eqn:Hfind; last done.
    apply list_find_Some in Hfind as [Hlookup [[Hkey Hx] _]].
    cbn in Hkey. subst k. case_bool_decide; last done. intros [= <-].
    exists x. split; first done. split; last done. by eapply list_elem_of_lookup_2.
  Qed.

  Lemma literal_available :
    is_Some literal_slot <-> ∃ x, identifies_literal x.
  Proof.
    split.
    - intros [i Hi]. destruct (literal_selected i Hi) as (x & _ & Hx). by exists x.
    - intros (x & Hin & Hx & Hall). unfold literal_slot.
      destruct (list_find _ _) as [[i [y k]]|] eqn:Hfind.
      + apply list_find_Some in Hfind as [Hi [Hy _]].
        have Heq : y = x.
        { exact (proj1 (Forall_lookup _ _) Hall i (y,k) Hi Hy). }
        subst y. rewrite bool_decide_true; last done. by exists i.
      + apply list_find_None in Hfind.
        apply list_elem_of_lookup in Hin as [i Hi]. exfalso.
        apply (proj1 (Forall_lookup _ _) Hfind i (x,key) Hi). done.
  Qed.

  Lemma literal_evidence {W E} (tm : text_model W Id E) w i :
    names_valid tm w entries -> literal_slot = Some i ->
    ∃ x, name_at entries i = Some (x,key) ∧ identifies_literal x ∧
      x ∈ pool_roots table ∧ valid_text key ∧ payload tm w x = Some key.
  Proof.
    intros Hnames Hi. destruct (literal_selected _ Hi) as (x & Hslot & Hidentity).
    exists x. split; first done. split; first done.
    exact (field_spelling tm table w i x key Hnames Hslot).
  Qed.
End Names.

Section Choice.
  Context `{EqDecision Id}.
  Variable table : pools Id.
  Variable key : text.
  Local Notation entries := (name_literals table).

  Lemma literal_with_identity x :
    is_Some (literal_slot table key (Some x)) <-> (x,key) ∈ entries.
  Proof.
    rewrite literal_available. split.
    - by intros (y & Hin & [Hbad|[= ->]] & _).
    - intros Hin. exists x. split; first done. split; first by right.
      apply Forall_lookup. intros i [y k] _ [_ [Hbad|[= Heq]]]; first done.
      cbn in Heq. by rewrite Heq.
  Qed.

  Lemma literal_by_spelling :
    is_Some (literal_slot table key None) <->
      ∃ x, (x,key) ∈ entries ∧ (∀ y, (y,key) ∈ entries -> y = x).
  Proof.
    rewrite literal_available. split.
    - intros (x & Hin & _ & Hall). exists x. split; first done.
      intros y Hy. apply list_elem_of_lookup in Hy as [i Hi].
      apply (proj1 (Forall_lookup _ _) Hall i (y,key) Hi). by split; last left.
    - intros (x & Hin & Hall). exists x. split; first done. split; first by left.
      apply Forall_lookup. intros i [y k] Hi [Hkey _]. cbn in Hkey. subst k.
      apply Hall. by eapply list_elem_of_lookup_2.
  Qed.
End Choice.

Section Constants.
  Context `{EqDecision Id}.
  Variable table : pools Id.
  Variable x : Id.

  (* Object constants select an identity. Equal values, including
     equal integers, need not identify interchangeable slots. *)
  Definition constant_slot := resolve x (constants table).

  Lemma constant_selected i :
    constant_slot = Some i -> constants table !! i = Some x ∧ x ∈ pool_roots table.
  Proof.
    intros Hi. have Hx : constants table !! i = Some x.
    { unfold constant_slot in Hi. induction (constants table) as [|y ys IH] in i, Hi |- *; first done.
      cbn [resolve] in Hi. destruct (decide (x = y)) as [->|Hne]; first by injection Hi as <-.
      apply fmap_Some in Hi as (j & Hj & ->). by apply IH. }
    split; first done. apply elem_of_app. left. by eapply list_elem_of_lookup_2.
  Qed.

  Lemma constant_available : is_Some constant_slot <-> x ∈ constants table.
  Proof.
    split.
    - intros [i Hi]. by eapply list_elem_of_lookup_2; apply (constant_selected i Hi).
    - unfold constant_slot. induction (constants table) as [|y ys IH]; first by rewrite elem_of_nil.
      rewrite elem_of_cons. cbn [resolve]. destruct (decide (x = y)); first by exists 0.
      intros [Heq|Hin]; first done. destruct (IH Hin) as [i Hi]. exists (S i). by rewrite Hi.
  Qed.
End Constants.
