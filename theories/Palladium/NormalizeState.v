From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Named Normalize.

Definition workspace Name V := list (temporary Name * V).
Definition slot_relation Name V A B := nat -> workspace Name V -> A -> B -> Prop.

Section State.
  Context `{EqDecision Name} {V : Type}.
  Implicit Types (n m k : nat) (before mid after : workspace Name V).

  Definition embedded (locals : list (Name * V)) before :=
    ∀ x, fetch (inl x) before = fetch x locals.

  (* Growth may add temporaries. The user's names and all previously
     allocated slots remain valid, including several copies of a value. *)
  Record grows n before m after : Prop := Grows {
    monotone_slots : n ≤ m;
    previous_locals : ∀ x, fetch (inl x) after = fetch (inl x) before;
    previous_slots : ∀ i, i < n -> fetch (inr i) after = fetch (inr i) before
  }.

  Definition stored : slot_relation Name V nat V :=
    λ n env i v, i < n ∧ fetch (inr i) env = Some v.

  Lemma grows_refl n before : grows n before n before.
  Proof. by constructor. Qed.

  Lemma grows_trans n before m mid k after :
    grows n before m mid -> grows m mid k after -> grows n before k after.
  Proof.
    intros [Hn Ha Hb] [Hm Hc Hd]. constructor; first lia.
    - intros x. by rewrite Hc Ha.
    - intros i Hi. rewrite Hd; [by apply Hb|lia].
  Qed.

  Lemma grows_embedded locals n before m after :
    grows n before m after -> embedded locals before -> embedded locals after.
  Proof. intros [_ H _] He x. by rewrite H He. Qed.

  Lemma grows_stored n before m after i v :
    grows n before m after -> stored n before i v -> stored m after i v.
  Proof. intros [Hn _ H] [Hi Hv]. split; first lia. by rewrite H. Qed.

  Lemma fresh_stored n before v :
    grows n before (S n) ((inr n,v)::before) ∧
    stored (S n) ((inr n,v)::before) n v.
  Proof.
    split.
    - constructor; first lia.
      + intros x. cbn [fetch]. by case_decide.
      + intros i Hi. cbn [fetch]. case_decide; last done. simplify_eq. lia.
    - split; first lia. cbn [fetch]. by case_decide.
  Qed.

  Lemma embedded_zip (names : list Name) (values : list V) :
    embedded (zip names values) (zip (inl <$> names) values).
  Proof.
    intros x. induction names as [|name names IH] in values |- *; first done.
    destruct values as [|v vs]; first done. cbn [fmap list_fmap map zip zip_with fetch].
    repeat case_decide; congruence.
  Qed.
End State.
