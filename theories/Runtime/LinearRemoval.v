From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace OnError Number Mutation SequenceStorage
  HashProbe TableLookup SetRemoval SetStorage SetPrefix SetPatch SetResident LinearSet LinearSearch.

Section Removal.
  Context `{Countable Id} {maximum : Z}.
  Variable common : hash_value maximum.
  Variables target negative empty_error : Id.
  Local Notation m := (probes common negative).
  Local Notation state := (set_world Id).
  Local Notation good := (valid common target).
  Implicit Types (w : state) (x key : Id).

  Local Notation r := (removal empty_error).
  Local Notation impl := (model common target negative empty_error).
  Local Notation pick w x := (next (table w x) (cursor w x)).

  Definition cleared w x := overwrite w x (empty_table 0).
  Definition removed w x i (n : Z) := write w x (SetPayload (unlinked (table w x) i) n).
  Definition discarded w x key :=
    match locate (table w x) key with
    | Some i => removed w x i (cursor w x)
    | None => w
    end.

  Lemma replace_at w x t n after :
    registered w x ->
    (SetRemoval.replace m r x t n w after <-> after = write w x (SetPayload t n)).
  Proof.
    intros Hreg. split; first by intros [-> _].
    intros ->. split; first done. rewrite /= /table /cursor (written _ _ _ Hreg). done.
  Qed.

  Lemma retained_all (keys : list Id) err w after :
    release_all (release_key m) keys err w after <-> after = w.
  Proof.
    induction keys as [|key keys IH]; first done.
    split.
    - intros (mid & Heq & Hdrop). change (mid = w) in Heq. subst mid. by apply IH.
    - intros Heq. exists w. split; first done. by apply IH.
  Qed.

  Lemma clear_at w x after :
    good w x -> (empty_set impl x w after <-> after = cleared w x).
  Proof.
    intros [_ [Hreg _]]. split.
    - intros (mid & Hdetach & Hdrop). apply retained_all in Hdrop. subst after.
      exact (proj1 (replace_at _ _ _ _ _ Hreg) Hdetach).
    - intros ->. exists (cleared w x). split; last by apply retained_all.
      by apply replace_at.
  Qed.

  Lemma clear_valid w x :
    good w x -> good (cleared w x) x /\ members (table (cleared w x) x) = [] /\
      cursor (cleared w x) x = cursor w x.
  Proof.
    intros [Hx [Hreg _]]. split.
    - split; first done. split; first by apply registered_write.
      exists []. rewrite /table /cleared /overwrite (written _ _ _ Hreg). apply empty_prefix.
    - by rewrite /table /cursor /cleared /overwrite (written _ _ _ Hreg).
  Qed.

  Lemma removal_transfer w x i key n :
    good w x -> resident_at (table w x) i = Some (i,key) ->
    balanced (current w x) [] (SetPayload (unlinked (table w x) i) n) [key] /\
    good (removed w x i n) x /\ key ∉ members (table (removed w x i n) x).
  Proof.
    intros [Hx [Hreg [xs Hprefix]]] Hread.
    destruct (unlink_valid _ _ _ _ _ Hprefix Hread) as [Hnew [Hperm Habsent]].
    split; first exact (Permutation_sym Hperm). split.
    - split; first done. split; first by apply registered_write.
      exists (patch xs (Z.to_nat i) None).
      rewrite /removed /table (written _ _ _ Hreg). exact Hnew.
    - rewrite /removed /table (written _ _ _ Hreg). exact Habsent.
  Qed.

  Lemma withdraw_at w x key after :
    good w x -> key ∈ members (table w x) ->
    (withdraw m r x key w after <-> after = discarded w x key).
  Proof.
    intros [_ [Hreg [xs Hprefix]]] Hkey.
    destruct (locate_member _ _ _ _ Hprefix Hkey) as (i & Hindex & Hi).
    rewrite /discarded Hindex. split.
    - intros (j & Hj & Hreplace).
      have Hj' : locate (table w x) key = Some j by exact (locate_at _ _ _ _ _ Hprefix Hj). rewrite Hindex in Hj'. injection Hj' as ->.
      by apply replace_at in Hreplace.
    - intros ->. exists i. split; first done. by apply replace_at.
  Qed.

  Lemma absent_location w x key :
    good w x -> key ∉ members (table w x) -> locate (table w x) key = None.
  Proof.
    intros [_ [_ [xs [Hl [Hcap _]]]]] Hnot.
    have Hfit : fits (table w x) xs by unfold fits; lia.
    rewrite (members_layout _ _ _ Hl Hfit) occupied_member in Hnot.
    rewrite /locate (view_layout _ _ _ Hl Hfit).
    have Hempty : list_find (λ cell, cell = Some key) xs = None.
    { apply list_find_None. apply Forall_forall. by intros cell Hin ->. }
    by rewrite Hempty.
  Qed.

  Lemma discard_at w x key :
    good w x -> effect_at (key_call impl DiscardKey x key) w
      (Returned (bool_decide (key ∈ members (table w x)))) (discarded w x key).
  Proof.
    intros Hgood out after.
    etransitivity; first exact (discard_exact m impl x key w out after).
    rewrite (chain_at _ _ _ _ _ (resident_at_key common target negative w x key Hgood)).
    case_bool_decide as Hkey; last by rewrite /discarded (absent_location _ _ _ Hgood Hkey).
    split.
    - intros [-> (mid & Hwithdraw & ->)]. split; first done. by apply withdraw_at in Hwithdraw.
    - intros [-> ->]. split; first done. exists (discarded w x key).
      split; [by apply withdraw_at|done].
  Qed.

  Lemma discard_valid w x key :
    good w x -> good (discarded w x key) x /\ key ∉ members (table (discarded w x key) x).
  Proof.
    intros Hgood. destruct (decide (key ∈ members (table w x))) as [Hin|Hnot].
    - have [_ [_ [xs Hprefix]]] := Hgood.
      destruct (locate_member _ _ _ _ Hprefix Hin) as (i & Hindex & Hi).
      rewrite /discarded Hindex. exact (proj2 (removal_transfer _ _ _ _ _ Hgood Hi)).
    - by rewrite /discarded (absent_location _ _ _ Hgood Hnot).
  Qed.

  Lemma pop_at w x i key :
    good w x -> pick w x = Some (i,key) ->
    effect_at (pop_key impl x) w (Returned key) (removed w x i (i + 1)).
  Proof.
    intros [_ [Hreg _]] Hpick out after.
    change (pop m r x w out after <-> out = Returned key /\ after = removed w x i (i + 1)). rewrite /pop.
    change (selected m r w x = Some (i,key)) in Hpick.
    by rewrite Hpick (replace_at _ _ _ _ _ Hreg).
  Qed.

  Lemma pop_empty w x :
    good w x -> members (table w x) = [] ->
    effect_at (pop_key impl x) w (Raised empty_error) w.
  Proof.
    intros [_ [_ [xs Hprefix]]] Hempty out after.
    have Hnone : selected m r w x = None by apply (next_none _ _ _ _ Hprefix).
    change (pop m r x w out after <-> out = Raised empty_error /\ after = w). rewrite /pop Hnone.
    split; [by intros (e & -> & -> & ->)|by intros [-> ->]; exists empty_error].
  Qed.

  Lemma pop_error w x e after :
    good w x -> (pop_key impl x w (Raised e) after <->
      members (table w x) = [] /\ e = empty_error /\ after = w).
  Proof.
    intros [_ [_ [xs Hprefix]]].
    etransitivity; first exact (pop_raised m r x w e after).
    by rewrite /selected /= (next_none _ _ _ _ Hprefix).
  Qed.
End Removal.
